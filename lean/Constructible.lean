import Analytical

/-!
# Chunk 4: Gödel's constructible hierarchy `L_α[A]`, the classes `L[A]` and `L`, and `V = L[A]`

* `LsetA` : the language of set theory with one extra unary predicate symbol `P` (read: `z ∈ A`).
* `DefA A X` : the subsets of `X` that are first-order definable, with parameters from `X`, over `(X, ∈, A ∩ X)`.
* `LA A α` : `L_α[A] = ⋃_{β < α} Def_A(L_β[A])` (the usual hierarchy: `L_0 = ∅`, `L_{β+1} = Def(L_β)`, unions at
  limits; the union form gives the same sets because the levels increase and `L_β ⊆ Def(L_β)`).
* `LClass A` : the class `L[A] = ⋃_α L_α[A]`; `L = L[∅]`.
* `IsVeqLA A M` : for a transitive set `M`, "`M ⊨ V = L[A]`", in the absolute form `M = L_{o(M)}[A]` where
  `o(M)` is the least ordinal not in `M`. (For transitive models of ZF⁻ this is equivalent to `M` satisfying the
  sentence `V = L[A]`, by absoluteness of the `L[A]`-hierarchy.)

Sanity checks: `X ∈ Def_A(X)`; `X ⊆ Def_A(X)` for transitive `X`; every level `L_α[A]` is transitive; the levels
increase.
-/

namespace SetLang

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

/-- Relation symbols: `∈` and a unary predicate. -/
inductive RelA : ℕ → Type
  | mem : RelA 2
  | pred : RelA 1

/-- The language of set theory with a unary predicate. -/
def LsetA : Language.{0, 0} := ⟨fun _ => Empty, RelA⟩

/-- `X`, as a structure for `LsetA` with the predicate interpreted as `A`. -/
def EltsA (_A : ZFSet.{u}) (X : ZFSet.{u}) : Type (u + 1) := {z : ZFSet.{u} // z ∈ X}

instance eltsAStr (A X : ZFSet.{u}) : LsetA.Structure (EltsA A X) where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {n} r xs => match n, r with
    | 2, RelA.mem => (xs 0).1 ∈ (xs 1).1
    | 1, RelA.pred => (xs 0).1 ∈ A

/-- `Y ⊆ X` is definable over `(X, ∈, A)` with parameters from `X`. -/
def IsDefinableA (A X Y : ZFSet.{u}) : Prop :=
  ∃ (k : ℕ) (φ : LsetA.BoundedFormula Empty (k + 1)) (ps : Fin k → EltsA A X),
    ∀ z (h : z ∈ X), z ∈ Y ↔ φ.Realize default (Fin.snoc ps (⟨z, h⟩ : EltsA A X))

/-- `Def_A(X)` : the definable subsets of `X`. -/
noncomputable def DefA (A X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun Y => IsDefinableA A X Y) (ZFSet.powerset X)

/-- `L_α[A]`. -/
noncomputable def LA (A : ZFSet.{u}) (o : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun a : Set.Iio o => DefA A (LA A a)
termination_by o
decreasing_by exact a.2

/-- The class `L[A]`. -/
def LClass (A : ZFSet.{u}) : Set ZFSet.{u} := {z | ∃ o, z ∈ LA A o}

/-- Gödel's constructible universe `L`. -/
def Lconstr : Set ZFSet.{u} := LClass ∅

/-- `o(M)` : the least ordinal not in `M`. -/
noncomputable def ordHeight (M : ZFSet.{u}) : Ordinal.{u} := sInf {o | Ordinal.toZFSet o ∉ M}

/-- `M ⊨ V = L[A]` for a transitive set `M`, in absolute form: `M = L_{o(M)}[A]`. -/
def IsVeqLA (A M : ZFSet.{u}) : Prop := M = LA A (ordHeight M)

/-! ### Sanity checks -/

lemma mem_DefA {A X Y : ZFSet.{u}} : Y ∈ DefA A X ↔ Y ⊆ X ∧ IsDefinableA A X Y := by
  unfold DefA; rw [ZFSet.mem_sep, ZFSet.mem_powerset]

lemma LA_eq (A : ZFSet.{u}) (o : Ordinal.{u}) :
    LA A o = ZFSet.iUnion fun a : Set.Iio o => DefA A (LA A a) := by
  rw [LA]

lemma mem_LA {A x : ZFSet.{u}} {o : Ordinal.{u}} : x ∈ LA A o ↔ ∃ a < o, x ∈ DefA A (LA A a) := by
  rw [LA_eq, ZFSet.mem_iUnion]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩; exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, h⟩

/-- `X` is a definable subset of itself (defined by `⊤`). -/
theorem self_mem_DefA (A X : ZFSet.{u}) : X ∈ DefA A X := by
  rw [mem_DefA]
  refine ⟨fun z hz => hz, 0, ⊤, Fin.elim0, fun z h => ?_⟩
  simp only [BoundedFormula.realize_top, iff_true]
  exact h

/-- the formula `x₀ ∈ x₁` of `LsetA` -/
def memA01 : LsetA.BoundedFormula Empty 2 :=
  Relations.boundedFormula₂ (L := LsetA) (show LsetA.Relations 2 from RelA.mem) (&1) (&0)

/-- If `X` is transitive, every element of `X` is a definable subset of `X` (with itself as parameter). -/
theorem subset_DefA {A X : ZFSet.{u}} (hX : X.IsTransitive) : X ⊆ DefA A X := by
  intro y hy
  rw [mem_DefA]
  refine ⟨hX.subset_of_mem hy, 1, memA01, fun _ => (⟨y, hy⟩ : EltsA A X), fun z h => ?_⟩
  simp only [memA01, BoundedFormula.realize_rel₂]
  show z ∈ y ↔ _
  simp [Fin.snoc]
  rfl

/-- The levels increase. -/
theorem LA_mono (A : ZFSet.{u}) {a b : Ordinal.{u}} (h : a ≤ b) : LA A a ⊆ LA A b := by
  intro x hx
  rw [mem_LA] at hx ⊢
  obtain ⟨c, hc, hx⟩ := hx
  exact ⟨c, lt_of_lt_of_le hc h, hx⟩

/-- Every level `L_α[A]` is transitive. -/
theorem LA_transitive (A : ZFSet.{u}) (o : Ordinal.{u}) : (LA A o).IsTransitive := by
  induction o using Ordinal.induction with
  | h o ih =>
    intro y hy z hz
    rw [mem_LA] at hy
    obtain ⟨a, ha, hy⟩ := hy
    have hsub := (mem_DefA.1 hy).1
    have hz' : z ∈ LA A a := hsub hz
    have : z ∈ DefA A (LA A a) := subset_DefA (ih a ha) hz'
    exact mem_LA.2 ⟨a, ha, this⟩

/-- `L_β[A] ∈ L_{β+1}[A]`. -/
theorem LA_mem_LA_succ (A : ZFSet.{u}) (b : Ordinal.{u}) : LA A b ∈ LA A (Order.succ b) :=
  mem_LA.2 ⟨b, Order.lt_succ b, self_mem_DefA A _⟩

end SetLang
