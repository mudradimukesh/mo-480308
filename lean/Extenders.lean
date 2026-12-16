import Woodin
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Data.Finset.Sort

/-!
# Part 3, steps A–B: ultrapowers and extenders

**Ultrapowers by an ultrafilter** (any language, any structure): `Ult u N` is Mathlib's ultraproduct of the constant
family `N`; `ultEmb u : N → Ult u N` is the diagonal embedding. Łoś's theorem (from Mathlib) gives that `ultEmb u`
is elementary (`ultEmb_realize`), and we package it as a Mathlib `ElementaryEmbedding`. Sanity check: for a
principal ultrafilter the embedding is onto (`ultEmb_surjective_of_principal`).

**Extenders** (`IsExtender E κ λ`), following Kanamori, *The Higher Infinite*, Def. 26.1: a family of
ultrafilters `E a` on finite sets of ordinals, indexed by `a ∈ [λ]^{<ω}`, with
* `E a` concentrating on `[κ]^{|a|}` and `κ`-complete, `E {α}` principal at `{α}` for `α < κ`, some `E a` not
  `κ⁺`-complete;
* coherence along the projections `proj b a : [κ]^{|b|} → [κ]^{|a|}` (keep the coordinates of `s` at the positions
  that `a` occupies in `b`);
* normality; well-foundedness (countably many measure-one sets can be realised by one order-preserving map).
The *extender ultrapower* `Ult(V, E)` is given by its equality and membership relations on representatives
`(a, f)` with `f : [κ]^{|a|} → V` (`ultEq`, `ultMem`); `IsWellFoundedExt E` says `Ult(V, E)` is well-founded.

The exact clauses should be checked against Kanamori's text (they are written from the standard definition).
-/

namespace SetLang

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter

universe u v w

/-! ### Ultrapowers by ultrafilters -/

section Ultrapower
variable {L : Language.{v, w}} {α : Type*} (U : Ultrafilter α) (N : Type*) [L.Structure N] [Nonempty N]

/-- The ultrapower `N^α / U`. -/
abbrev Ult := (U : Filter α).Product (fun _ : α => N)

/-- The diagonal embedding `N → N^α / U`. -/
def ultEmb (x : N) : Ult U N := ((fun _ : α => x : ∀ _ : α, N) : (U : Filter α).Product (fun _ : α => N))

variable {U N}

/-- Łoś: the diagonal embedding is elementary (formulas with free and bound variables). -/
theorem ultEmb_realize' {β : Type*} {n : ℕ} (φ : L.BoundedFormula β n) (vs : β → N) (xs : Fin n → N) :
    φ.Realize (fun i => ultEmb U N (vs i)) (fun i => ultEmb U N (xs i)) ↔ φ.Realize vs xs :=
  (Ultraproduct.boundedFormula_realize_cast (u := U) (M := fun _ : α => N) φ
    (fun i _ => vs i) (fun i _ => xs i)).trans Filter.eventually_const

/-- Łoś for sentences-with-parameters (no free variables). -/
theorem ultEmb_realize {n : ℕ} (φ : L.BoundedFormula Empty n) (xs : Fin n → N) :
    φ.Realize default (fun i => ultEmb U N (xs i)) ↔ φ.Realize default xs := by
  have h := ultEmb_realize' (U := U) φ (default : Empty → N) xs
  rwa [show (fun i => ultEmb U N ((default : Empty → N) i)) = default from funext fun e => e.elim] at h

/-- The diagonal embedding as a Mathlib elementary embedding. -/
noncomputable def ultElem (U : Ultrafilter α) (N : Type*) [L.Structure N] [Nonempty N] :
    ElementaryEmbedding L N (Ult U N) where
  toFun := ultEmb U N
  map_formula' := by
    intro n φ xs
    have h := ultEmb_realize' (U := U) φ xs (default : Fin 0 → N)
    rw [show (fun i => ultEmb U N ((default : Fin 0 → N) i)) = default from funext fun i => i.elim0] at h
    exact h

/-- For a principal ultrafilter the ultrapower is isomorphic to `N` (the embedding is onto). -/
theorem ultEmb_surjective_of_principal (a : α) : Function.Surjective (ultEmb (pure a : Ultrafilter α) N) := by
  intro y
  obtain ⟨f, rfl⟩ := Quotient.exists_rep y
  refine ⟨f a, Quotient.sound ?_⟩
  show ∀ᶠ b in ((pure a : Ultrafilter α) : Filter α), f a = f b
  rw [Ultrafilter.coe_pure, Filter.eventually_pure]

end Ultrapower

/-! ### Extenders -/

/-- `[κ]^{m}` : the finite sets of `m` ordinals below `κ`. -/
def FinSub (κ : Ordinal.{u}) (m : ℕ) : Set (Finset Ordinal.{u}) := {s | (∀ x ∈ s, x < κ) ∧ s.card = m}

/-- Projection `[κ]^{|b|} → [κ]^{|a|}` for `a ⊆ b`: keep the coordinates of `s` at the positions occupied by `a` in
`b` (both listed in increasing order). -/
noncomputable def proj (b a s : Finset Ordinal.{u}) : Finset Ordinal.{u} :=
  (((s.sort (· ≤ ·)).zip (b.sort (· ≤ ·))).filter (fun p => decide (p.2 ∈ a))).map Prod.fst |>.toFinset

/-- The coordinate of `s` at the position of `β` in `b`. -/
noncomputable def coord (b s : Finset Ordinal.{u}) (β : Ordinal.{u}) : Ordinal.{u} :=
  (((s.sort (· ≤ ·)).zip (b.sort (· ≤ ·))).find? (fun p => decide (p.2 = β))).map Prod.fst |>.getD 0

/-- A family of ultrafilters indexed by finite sets of ordinals. -/
abbrev ExtFamily := Finset Ordinal.{u} → Ultrafilter (Finset Ordinal.{u})

/-- `E` is a `(κ, λ)`-extender (Kanamori, Def. 26.1). -/
def IsExtender (E : ExtFamily.{u}) (κ lam : Ordinal.{u}) : Prop :=
  κ ≤ lam ∧
  -- concentration and κ-completeness
  (∀ a : Finset Ordinal.{u}, (∀ x ∈ a, x < lam) →
    FinSub κ a.card ∈ E a ∧
    ∀ S : Set (Set (Finset Ordinal.{u})), Cardinal.mk S < Cardinal.lift.{u + 1} κ.card →
      (∀ X ∈ S, X ∈ E a) → ⋂₀ S ∈ E a) ∧
  -- below κ the extender is trivial
  (∀ x < κ, ({({x} : Finset Ordinal.{u})} : Set (Finset Ordinal.{u})) ∈ E {x}) ∧
  -- some measure is not κ⁺-complete
  (∃ a : Finset Ordinal.{u}, (∀ x ∈ a, x < lam) ∧ ∃ S : Set (Set (Finset Ordinal.{u})),
    Cardinal.mk S ≤ Cardinal.lift.{u + 1} κ.card ∧ (∀ X ∈ S, X ∈ E a) ∧ ⋂₀ S ∉ E a) ∧
  -- coherence
  (∀ a b : Finset Ordinal.{u}, a ⊆ b → (∀ x ∈ b, x < lam) → ∀ X : Set (Finset Ordinal.{u}),
    X ∈ E a ↔ {s | proj b a s ∈ X} ∈ E b) ∧
  -- normality
  (∀ (a : Finset Ordinal.{u}) (f : Finset Ordinal.{u} → Ordinal.{u}), (∀ x ∈ a, x < lam) →
    {s | ∃ m ∈ s, f s < m} ∈ E a →
    ∃ β, (∃ m ∈ a, β < m) ∧
      {s | f (proj (insert β a) a s) = coord (insert β a) s β} ∈ E (insert β a)) ∧
  -- well-foundedness
  (∀ (as : ℕ → Finset Ordinal.{u}) (Xs : ℕ → Set (Finset Ordinal.{u})), (∀ n, ∀ x ∈ as n, x < lam) →
    (∀ n, Xs n ∈ E (as n)) →
    ∃ d : Ordinal.{u} → Ordinal.{u}, (∀ x y, x < y → (∃ n, x ∈ as n) → (∃ n, y ∈ as n) → d x < d y) ∧
      (∀ x, (∃ n, x ∈ as n) → d x < κ) ∧ ∀ n, (as n).image d ∈ Xs n)

/-- Representatives of elements of the extender ultrapower `Ult(V, E)`. -/
abbrev ExtRep := Finset Ordinal.{u} × (Finset Ordinal.{u} → ZFSet.{u})

/-- Equality in `Ult(V, E)`. -/
def ultEq (E : ExtFamily.{u}) (p q : ExtRep.{u}) : Prop :=
  {s | p.2 (proj (p.1 ∪ q.1) p.1 s) = q.2 (proj (p.1 ∪ q.1) q.1 s)} ∈ E (p.1 ∪ q.1)

/-- Membership in `Ult(V, E)`. -/
def ultMem (E : ExtFamily.{u}) (p q : ExtRep.{u}) : Prop :=
  {s | p.2 (proj (p.1 ∪ q.1) p.1 s) ∈ q.2 (proj (p.1 ∪ q.1) q.1 s)} ∈ E (p.1 ∪ q.1)

/-- `Ult(V, E)` is well-founded. -/
def IsWellFoundedExt (E : ExtFamily.{u}) : Prop := WellFounded (ultMem E)


/-! ### Sanity checks for extenders -/

/-- Projecting onto all coordinates changes nothing. -/
theorem proj_self (b s : Finset Ordinal.{u}) (h : s.card = b.card) : proj b b s = s := by
  unfold proj
  rw [List.filter_eq_self.2 (fun p hp => by
    simp only [decide_eq_true_eq]
    exact (Finset.mem_sort _).1 (List.of_mem_zip hp).2)]
  rw [List.map_fst_zip (by simp [h])]
  exact Finset.sort_toFinset _ _

/-- Equality in the extender ultrapower is reflexive. -/
theorem ultEq_refl (E : ExtFamily.{u}) (p : ExtRep.{u}) : ultEq E p p := by
  unfold ultEq
  simp only [Set.setOf_true, Filter.univ_mem, Ultrafilter.mem_coe]
  exact Filter.univ_mem

end SetLang
