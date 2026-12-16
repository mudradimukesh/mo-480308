import Woodin

/-!
# Chunk 8: the questions as Lean statements (what can be stated with chunks 1–6)

**Part 2** is fully expressible with the definitions built so far, and is stated below twice: the base question and
the stronger variant in the parenthesis.

**Part 1** asks for the consistency strength of a first-order theory. Stating it needs the sentence "some real is
not Δ¹₃ in any transitive model of ZFC\P" as a sentence of `Lset` (satisfaction for set models coded inside set
theory), and "ZFC + there is a Woodin cardinal" as an `Lset`-theory. Not yet available (see NOTES.md).

**Part 3** needs the inner model `M₁` and the sharp `M₁#` (fine structure and iterability). Not yet available.
-/

namespace SetLang

universe u

open FirstOrder FirstOrder.Language in
/-- a class `W`, as an `LsetA`-structure with the predicate interpreted as `A` -/
def ClassA (_A : ZFSet.{u}) (W : Set ZFSet.{u}) : Type (u + 1) := {z : ZFSet.{u} // z ∈ W}

open FirstOrder FirstOrder.Language in
instance classAStr (A : ZFSet.{u}) (W : Set ZFSet.{u}) : LsetA.Structure (ClassA A W) where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {n} r xs => match n, r with
    | 2, RelA.mem => (xs 0).1 ∈ (xs 1).1
    | 1, RelA.pred => (xs 0).1 ∈ A

/-- The true `0#` (computed in `V`). -/
def zeroSharp : Set ℕ := sharpIn (Set.univ : Set ZFSet.{u}) ∅

/-- "Every real has a sharp." -/
def AllRealsHaveSharps : Prop := ∀ x : ZFSet.{u}, x ⊆ omegaSet.{u} → SharpExistsIn Set.univ x

/-- `M` is a transitive model of `ZFC + V = L[0#]`, where `0#` is computed in `M`. -/
def IsTransModelZFCVeqL0Sharp (M : ZFSet.{u}) : Prop :=
  IsTransitiveModel ZFC M ∧ SharpExistsIn (ofSet M) ∅ ∧
    IsVeqLA (realToSet (sharpIn (ofSet M) ∅)) M

/-- **Part 2 (base question).** If every real has a sharp, is every real `r` with `0# ∉ L[r]` Δ¹₃ in some
transitive model of `ZFC + V = L[0#]`? (A proof of this statement answers "yes"; a proof of its negation, "no".) -/
def Part2 : Prop :=
  AllRealsHaveSharps.{u} →
    ∀ r : Set ℕ, realToSet.{u} zeroSharp.{u} ∉ LClass (realToSet.{u} r) →
      ∃ M : ZFSet.{u}, IsTransModelZFCVeqL0Sharp M ∧ IsDeltaIn 3 (ofSet M) r

/-- **Part 2 (strong variant).** Same, with `r` moreover computable from the model's `0#`. -/
def Part2Strong : Prop :=
  AllRealsHaveSharps.{u} →
    ∀ r : Set ℕ, realToSet.{u} zeroSharp.{u} ∉ LClass (realToSet.{u} r) →
      ∃ M : ZFSet.{u}, IsTransModelZFCVeqL0Sharp M ∧ IsDeltaIn 3 (ofSet M) r ∧
        ComputableFrom r (sharpIn (ofSet M) ∅)

/-- The strong variant implies the base question. -/
theorem part2_of_strong : Part2Strong.{u} → Part2.{u} := by
  intro h hs r hr
  obtain ⟨M, hM, hd, -⟩ := h hs r hr
  exact ⟨M, hM, hd⟩


/-! ### Pieces of Part 3 that are already expressible -/

open FirstOrder FirstOrder.Language in
/-- `W` is an inner model of `T`: a transitive class containing every ordinal, with `(W, ∈) ⊨ T`. -/
def IsInnerModel (T : Lset.Theory) (W : Set ZFSet.{u}) : Prop :=
  IsTransitiveClass W ∧ (∀ o : Ordinal.{u}, o.toZFSet ∈ W) ∧ Elts W ⊨ T

open FirstOrder FirstOrder.Language in
/-- `W` is countably coded: for some real `x`, `W` is definable over `L[x]` from `x` (here: by a formula of `LsetA`
in `L[x]` with the predicate read as `x`, and `x` itself as a parameter). -/
def IsCountablyCoded (W : Set ZFSet.{u}) : Prop :=
  ∃ x : ZFSet.{u}, x ⊆ omegaSet.{u} ∧ ∃ (φ : LsetA.BoundedFormula Empty 2) (hx : x ∈ LClass x),
    ∀ z, z ∈ W ↔ ∃ hz : z ∈ LClass x,
      φ.Realize (L := LsetA) (M := ClassA x (LClass x)) default ![⟨z, hz⟩, ⟨x, hx⟩]

end SetLang
