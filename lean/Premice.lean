import Jensen

/-!
# Part 3, step D (first layer): extenders over a model, acceptability, potential premice

Source: J. Steel, *An outline of inner model theory* (Handbook of Set Theory), §§2.1–2.2 (author draft, Oct 2006,
pp. 6–12; copy in `resources/Steel-requested.pdf`). Numbering below is Steel's.

* `IsDelta0 φ` : `φ` is Σ₀ (every quantifier bounded, `∀x (x ∈ t → ψ)`).
* `IsSigma0Elem j M N` : `j` is a Σ₀-elementary embedding of the transitive set `M` into the transitive set `N`.
* `IsRudClosed M` : `M` is closed under the Gödel operations (the rudimentary functions are the compositions of
  these; Jech Thm 13.4 / Cor 13.5).
* `finZ s` : a finite set of ordinals as a set; `finSubZ κ m = [κ]^m`.
* `derivedExt j M κ λ` and `IsExtenderOver M E κ λ` : **Def. 2.1**: `E` is a `(κ, λ)` extender over `M` iff there is a
  nontrivial Σ₀-elementary `j : M → N`, `N` transitive and rudimentarily closed, `κ = crit(j)`, `λ < j(κ)`, and
  `E = {(a, x) | a ∈ [λ]^{<ω}, x ⊆ [κ]^{|a|}, x ∈ M, a ∈ j(x)}`.
* `IsAcceptableAt A α` : **Def. 2.3** (acceptability of the hierarchy `J^A`).
* `seqPred Es α` : the predicate `{(β, z) | β < α, z ∈ E_β}` coding an extender sequence below `α`;
  `JE Es α = J_α^{E↾α}`; `IsActive Es α` (`E_α ≠ ∅`) — **Defs. 2.6–2.7** (potential premice, active/passive).
* `IsAmenable M B` : **Def. 2.8**.

Not yet formalized here (next layer of D): the support `ν(E)` and generators (needs the factor maps between
extender ultrapowers), trivial completion, type Z, coherence and the initial segment condition of **Def. 2.4**
(fine extender sequences), and the amenable code `E^c_α` of Lemma 2.9.
-/

namespace SetLang

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

/-! ### Σ₀ formulas and Σ₀-elementary embeddings -/

/-- `φ` is Σ₀: built from atomic formulas by `→`, `⊥`, and bounded universal quantifiers `∀y (y ∈ xᵢ → ψ)`. -/
def IsDelta0 : {n : ℕ} → F n → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .imp φ ψ => IsDelta0 φ ∧ IsDelta0 ψ
  | n, .all (.imp a ψ) => (∃ i : Fin n, a = mem (top n) (up (x i))) ∧ IsDelta0 ψ
  | _, .all _ => False

/-- `j` maps the transitive set `M` Σ₀-elementarily into the transitive set `N`. -/
def IsSigma0Elem (j : ZFSet.{u} → ZFSet.{u}) (M N : ZFSet.{u}) : Prop :=
  M.IsTransitive ∧ N.IsTransitive ∧ ∃ h : ∀ z ∈ M, j z ∈ N,
    ∀ (n : ℕ) (φ : F n), IsDelta0 φ → ∀ (zs : Fin n → ZFSet.{u}) (hz : ∀ i, zs i ∈ M),
      φ.Realize default (fun i => mkE (ofSet M) (zs i) (hz i)) ↔
        φ.Realize default (fun i => mkE (ofSet N) (j (zs i)) (h _ (hz i)))

/-- `κ` is the critical point of `j` on `M`: the least ordinal of `M` moved by `j`. -/
def IsCritOn (j : ZFSet.{u} → ZFSet.{u}) (M : ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  κ.toZFSet ∈ M ∧ j κ.toZFSet ≠ κ.toZFSet ∧ ∀ γ < κ, j γ.toZFSet = γ.toZFSet

/-- `M` is rudimentarily closed: closed under the Gödel operations `G₁ … G₁₀`. -/
def IsRudClosed (M : ZFSet.{u}) : Prop :=
  ∀ (i : Fin 11), i.val < 10 → ∀ a ∈ M, ∀ b ∈ M, godelOp ∅ i a b ∈ M

/-! ### Finite sets of ordinals -/

/-- A finite set of ordinals, as a set. -/
noncomputable def finZ (s : Finset Ordinal.{u}) : ZFSet.{u} :=
  s.toList.foldr (fun o z => insert o.toZFSet z) ∅

/-- `[κ]^m` : the sets `finZ s` with `s` an `m`-element set of ordinals below `κ`. -/
def finSubZ (κ : Ordinal.{u}) (m : ℕ) : Set ZFSet.{u} :=
  {z | ∃ s : Finset Ordinal.{u}, z = finZ s ∧ (∀ o ∈ s, o < κ) ∧ s.card = m}

/-! ### Extenders over a model (Steel, Def. 2.1) -/

/-- The `(κ, λ)` extender derived from `j` over `M`, as a set of pairs `(a, x)`. -/
def derivedExt (j : ZFSet.{u} → ZFSet.{u}) (M : ZFSet.{u}) (κ lam : Ordinal.{u}) :
    Set (Finset Ordinal.{u} × ZFSet.{u}) :=
  {p | (∀ o ∈ p.1, o < lam) ∧ (∀ z ∈ p.2, z ∈ finSubZ κ p.1.card) ∧ p.2 ∈ M ∧ finZ p.1 ∈ j p.2}

/-- **Steel, Def. 2.1.** `E` is a `(κ, λ)` extender over the transitive, rudimentarily closed `M`. -/
def IsExtenderOver (M : ZFSet.{u}) (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (κ lam : Ordinal.{u}) : Prop :=
  κ < lam ∧ M.IsTransitive ∧ IsRudClosed M ∧
  ∃ (j : ZFSet.{u} → ZFSet.{u}) (N : ZFSet.{u}), IsSigma0Elem j M N ∧ IsRudClosed N ∧
    IsCritOn j M κ ∧ lam.toZFSet ∈ j κ.toZFSet ∧ E = derivedExt j M κ lam

/-- The measure `E_a = {x | (a, x) ∈ E}`. -/
def extMeasure (E : Set (Finset Ordinal.{u} × ZFSet.{u})) (a : Finset Ordinal.{u}) : Set ZFSet.{u} :=
  {x | (a, x) ∈ E}

/-! ### Acceptability (Steel, Def. 2.3) -/

/-- `f` maps `a` onto `b` (as a set-coded function). -/
def IsOntoSet (f a b : ZFSet.{u}) : Prop := IsFunSet f a b ∧ ∀ y ∈ b, ∃ z, ZFSet.pair z y ∈ f

/-- **Steel, Def. 2.3.** `A` is acceptable at `α`: whenever a new subset of `κ` appears in `J_{β+1}^A \ J_β^A`
(`β < α`), then `J_{β+1}^A ⊨ |J_β^A| ≤ κ`. -/
def IsAcceptableAt (A : ZFSet.{u}) (α : Ordinal.{u}) : Prop :=
  ∀ β < α, ∀ κ : Ordinal.{u},
    (∃ y, y ⊆ κ.toZFSet ∧ y ∈ JA A (Order.succ β) ∧ y ∉ JA A β) →
      JA A β = ∅ ∨ ∃ f ∈ JA A (Order.succ β), IsOntoSet f κ.toZFSet (JA A β)

/-! ### Potential premice (Steel, Defs. 2.6–2.8) -/

/-- An extender sequence: `E_β` is a set of codes `⟨a, x⟩ = ZFSet.pair (finZ a) x`. -/
abbrev ExtSeq := Ordinal.{u} → ZFSet.{u}

/-- The predicate coding `E ↾ α`: `{(β, z) | β < α, z ∈ E_β}`. -/
noncomputable def seqPred (Es : ExtSeq.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun b : Set.Iio α => img (fun z => ZFSet.pair (b.1.toZFSet) z) (Es b.1)

/-- `J_α^{E}` (built from `E ↾ α`). -/
noncomputable def JE (Es : ExtSeq.{u}) (α : Ordinal.{u}) : ZFSet.{u} := JA (seqPred Es α) α

/-- **Def. 2.7.** The potential premouse `J_α^E` is active if `E_α ≠ ∅`, passive otherwise. -/
def IsActive (Es : ExtSeq.{u}) (α : Ordinal.{u}) : Prop := Es α ≠ ∅

/-- **Def. 2.8.** `(M, ∈, B)` is amenable: `B ∩ x ∈ M` for every `x ∈ M`. -/
def IsAmenable (M B : ZFSet.{u}) : Prop := ∀ z ∈ M, B ∩ z ∈ M

/-! ### Sanity checks -/

/-- `finZ` lists exactly the ordinals of the finite set. -/
theorem mem_finZ {s : Finset Ordinal.{u}} {z : ZFSet.{u}} : z ∈ finZ s ↔ ∃ o ∈ s, o.toZFSet = z := by
  have key : ∀ l : List Ordinal.{u},
      z ∈ l.foldr (fun (o : Ordinal.{u}) (z : ZFSet.{u}) => insert o.toZFSet z) (∅ : ZFSet.{u}) ↔
        ∃ o ∈ l, o.toZFSet = z := by
    intro l
    induction l with
    | nil => simp
    | cons o l ih =>
      simp only [List.foldr_cons, ZFSet.mem_insert_iff, ih, List.mem_cons]
      constructor
      · rintro (rfl | ⟨o', ho', rfl⟩)
        · exact ⟨o, Or.inl rfl, rfl⟩
        · exact ⟨o', Or.inr ho', rfl⟩
      · rintro ⟨o', (rfl | ho'), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨o', ho', rfl⟩
  unfold finZ
  rw [key]
  simp only [Finset.mem_toList]

/-- `∀y (y ∈ x₀ → y = y)` is Σ₀. -/
example : IsDelta0 (∀' (mem (top 1) (up (x 0)) ⟹ Term.bdEqual (top 1) (top 1)) : F 1) :=
  ⟨⟨0, rfl⟩, trivial⟩

/-- An unbounded quantifier `∀y (y = y)` is not Σ₀. -/
example : ¬ IsDelta0 (∀' Term.bdEqual (top 1) (top 1) : F 1) := fun h => h

/-- `J_0^E = ∅`, so the empty sequence gives the trivial structure at `0`. -/
example (Es : ExtSeq.{u}) : JE Es 0 = ∅ := by
  ext z
  simp only [JE, mem_JA, ZFSet.notMem_empty, iff_false]
  rintro ⟨a, ha, -⟩
  exact absurd ha (by simp)

end SetLang
