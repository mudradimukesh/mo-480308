import Premice

/-!
# Part 3, step D (second layer): the internal extender ultrapower, generators, support, premouse types

Source: Steel, *An outline of inner model theory*, §2.1 pp. 7–9 and Def. 2.7 (local copy `resources/Steel.pdf`).

* `aeE E c P` : "for `E_c`-almost every `u`, `P u`" (some measure-one set `x ∈ E_c` is contained in `{u | P u}`).
* `finSubSet κ m` : `[κ]^m` as a set; `IsUltRep M κ λ p` : `p = (a, f)` with `a ∈ [λ]^{<ω}` and `f ∈ M` a function on
  `[κ]^{|a|}` — the representatives of `Ult(M, E)` (Steel p. 7, functions *in M*).
* `ultEqM E p q`, `ultMemM E p q` : `[a, f] = [b, g]` iff for `E_{a∪b}`-a.e. `u`, `f_{a,a∪b}(u) = g_{b,a∪b}(u)`;
  likewise for `∈̃`. Here `f_{a,c}(u) = f(u ∘ s)` is `appSet f (finZ (proj c a u))`.
* `constRep κ x` : the representative `({0}, c_x)` of `i_E(x)`; `idRep κ ξ` : the representative `({ξ}, id)` of the
  ordinal `ξ` (Steel: `[a, id] = a`).
* `IsGenerator M E κ λ ξ` : `ξ ≠ [a, f]` for all `f ∈ M`, `a ⊆ ξ` (Steel p. 8); `succCardIn M κ` : `κ^{+M}`;
  `supportNu M E κ λ` : `ν(E) = sup(κ^{+M} ∪ {ξ + 1 | ξ a generator})` (Def. 2.2).
* `PpmType` : types I, II, III of an active potential premouse (Def. 2.7).

Still open in D: the quotient structure `Ult(M, E)` with Σ₀-Łoś (needs the projection-composition lemma of
`resources/REVIEW.md` B.2), then trivial completion, type Z, coherence and the initial segment condition (Def. 2.4).
-/

namespace SetLang

universe u

/-- "for `E_c`-a.e. `u`, `P u`" -/
def aeE (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (c : Finset Ordinal.{u}) (P : Finset Ordinal.{u} → Prop) :
    Prop :=
  ∃ x, (c, x) ∈ E ∧ ∀ u : Finset Ordinal.{u}, finZ u ∈ x → P u

/-- `[κ]^m` as a set. -/
noncomputable def finSubSet (κ : Ordinal.{u}) (m : ℕ) : ZFSet.{u} :=
  ZFSet.sep (fun z => z ∈ finSubZ κ m) (ZFSet.powerset κ.toZFSet)

/-- representatives `(a, f)` of elements of `Ult(M, E)`: `a ∈ [λ]^{<ω}`, `f ∈ M` a function on `[κ]^{|a|}` -/
def IsUltRep (M : ZFSet.{u}) (κ lam : Ordinal.{u}) (p : Finset Ordinal.{u} × ZFSet.{u}) : Prop :=
  (∀ o ∈ p.1, o < lam) ∧ p.2 ∈ M ∧ ∃ b, IsFunSet p.2 (finSubSet κ p.1.card) b

/-- `f_{a,c}(u) = f(u ∘ s)` -/
noncomputable def liftApp (f : ZFSet.{u}) (c a u : Finset Ordinal.{u}) : ZFSet.{u} := appSet f (finZ (proj c a u))

/-- equality in `Ult(M, E)` -/
def ultEqM (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (p q : Finset Ordinal.{u} × ZFSet.{u}) : Prop :=
  aeE E (p.1 ∪ q.1) fun u => liftApp p.2 (p.1 ∪ q.1) p.1 u = liftApp q.2 (p.1 ∪ q.1) q.1 u

/-- membership `∈̃` in `Ult(M, E)` -/
def ultMemM (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (p q : Finset Ordinal.{u} × ZFSet.{u}) : Prop :=
  aeE E (p.1 ∪ q.1) fun u => liftApp p.2 (p.1 ∪ q.1) p.1 u ∈ liftApp q.2 (p.1 ∪ q.1) q.1 u

/-- the constant function with value `x` on `[κ]^1` -/
noncomputable def constFun (κ : Ordinal.{u}) (x : ZFSet.{u}) : ZFSet.{u} := ZFSet.prod (finSubSet κ 1) {x}

/-- the representative `({0}, c_x)` of `i_E(x)` -/
noncomputable def constRep (κ : Ordinal.{u}) (x : ZFSet.{u}) : Finset Ordinal.{u} × ZFSet.{u} :=
  ({0}, constFun κ x)

/-- the function `{o} ↦ o` on `[κ]^1` -/
noncomputable def idOne (κ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ o : Ordinal.{u}, o < κ ∧ p = ZFSet.pair (finZ {o}) o.toZFSet)
    (ZFSet.prod (finSubSet κ 1) κ.toZFSet)

/-- the representative `({ξ}, id)` of the ordinal `ξ` -/
noncomputable def idRep (κ ξ : Ordinal.{u}) : Finset Ordinal.{u} × ZFSet.{u} := ({ξ}, idOne κ)

/-- `ξ` is a generator of `E`: no `[a, f]` with `a ⊆ ξ` and `f ∈ M` equals `ξ` (Steel p. 8). -/
def IsGenerator (M : ZFSet.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam ξ : Ordinal.{u}) : Prop :=
  ξ < lam ∧ ∀ (a : Finset Ordinal.{u}) (f : ZFSet.{u}), (∀ o ∈ a, o < ξ) → IsUltRep M κ lam (a, f) →
    ¬ ultEqM E (a, f) (idRep κ ξ)

/-- `κ^{+M}` : the least cardinal of `M` above `κ`. -/
noncomputable def succCardIn (M : ZFSet.{u}) (κ : Ordinal.{u}) : Ordinal.{u} :=
  sInf {μ | κ < μ ∧ IsCardIn (ofSet M) μ}

/-- **Steel, Def. 2.2.** The support `ν(E) = sup(κ^{+M} ∪ {ξ + 1 | ξ is a generator of E})`. -/
noncomputable def supportNu (M : ZFSet.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u}) :
    Ordinal.{u} :=
  max (succCardIn M κ) (sSup {μ | ∃ ξ, IsGenerator M E κ lam ξ ∧ μ = Order.succ ξ})

/-- The types of an active potential premouse (Steel, Def. 2.7). -/
inductive PpmType | typeI | typeII | typeIII

/-- **Steel, Def. 2.7.** Type I if `ν = κ^{+M}`, type II if `ν` is a successor, type III if `ν` is a limit `> κ^{+M}`. -/
def HasPpmType (ν κplus : Ordinal.{u}) : PpmType → Prop
  | .typeI => ν = κplus
  | .typeII => ∃ μ, ν = Order.succ μ
  | .typeIII => Order.IsSuccLimit ν ∧ κplus < ν

/-! ### Sanity checks -/

/-- `ae` is monotone. -/
theorem aeE_mono {E : Set (Finset Ordinal.{u} × ZFSet.{u})} {c : Finset Ordinal.{u}}
    {P Q : Finset Ordinal.{u} → Prop} (h : ∀ u, P u → Q u) (hP : aeE E c P) : aeE E c Q := by
  obtain ⟨x, hx, hP⟩ := hP
  exact ⟨x, hx, fun u hu => h u (hP u hu)⟩

/-- Equality in the ultrapower is reflexive whenever the support measure is nonempty. -/
theorem ultEqM_refl {E : Set (Finset Ordinal.{u} × ZFSet.{u})} (p : Finset Ordinal.{u} × ZFSet.{u})
    (h : ∃ x, (p.1 ∪ p.1, x) ∈ E) : ultEqM E p p := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx, fun _ _ => rfl⟩

/-- Equality in the ultrapower is symmetric. -/
theorem ultEqM_symm {E : Set (Finset Ordinal.{u} × ZFSet.{u})} {p q : Finset Ordinal.{u} × ZFSet.{u}}
    (h : ultEqM E p q) : ultEqM E q p := by
  unfold ultEqM at h ⊢
  rw [Finset.union_comm]
  exact aeE_mono (fun u hu => hu.symm) h

/-- The type conditions I and III are exclusive. -/
example (ν κplus : Ordinal.{u}) (h1 : HasPpmType ν κplus .typeI) : ¬ HasPpmType ν κplus .typeIII := by
  rintro ⟨-, h⟩
  exact (lt_irrefl _ (h1 ▸ h))

end SetLang
