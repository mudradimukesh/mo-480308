import SetLangModel
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# Chunk 2: set models, class models, transitive models and ω-models

* `Elts W` : the elements of a class `W` (a set of `ZFSet`s), as an `Lset`-structure with the true `∈`.
  A set `M` is the class `↑M := {z | z ∈ M}`; inner models are classes.
* `IsTransitiveModel T M` : `M` is a transitive set and `(M, ∈) ⊨ T`.
* `IsOmegaModel T N` : an arbitrary structure `(N, E)` with `N ⊨ T` whose natural numbers are all standard,
  i.e. every `a` with `N ⊨ isNat[a]` is the `n`-th von Neumann numeral of `N` for some actual `n : ℕ`.
* `num n` : the von Neumann numeral `n` as a `ZFSet` (the ordinal `n`), and `omegaSet` the ordinal `ω`.
-/

namespace SetLang

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

/-! ### Classes and their elements as structures -/

/-- The elements of a class `W`, as a type. -/
abbrev Elts (W : Set ZFSet.{u}) := {z : ZFSet.{u} // z ∈ W}

instance eltsStr (W : Set ZFSet.{u}) : Lset.Structure (Elts W) where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {n} r xs => match n, r with
    | 2, Rel.mem => (xs 0).1 ∈ (xs 1).1

@[simp] lemma elts_relMap_mem (W : Set ZFSet.{u}) (xs : Fin 2 → Elts W) :
    RelMap (L := Lset) memSym xs ↔ (xs 0).1 ∈ (xs 1).1 := Iff.rfl

/-- A set, viewed as a class. -/
def ofSet (M : ZFSet.{u}) : Set ZFSet.{u} := {z | z ∈ M}

/-- A transitive class: members of members are members. -/
def IsTransitiveClass (W : Set ZFSet.{u}) : Prop := ∀ y ∈ W, ∀ z ∈ y, z ∈ W

/-- `M` is a transitive set model of the theory `T`: `M` is transitive and `(M, ∈) ⊨ T`. -/
def IsTransitiveModel (T : Lset.Theory) (M : ZFSet.{u}) : Prop :=
  M.IsTransitive ∧ Elts (ofSet M) ⊨ T

/-! ### Numerals -/

/-- The von Neumann numeral `n` (the finite ordinal `n`) as a set. -/
noncomputable def num (n : ℕ) : ZFSet.{u} := Ordinal.toZFSet (n : Ordinal.{u})

/-- The set `ω` of natural numbers (the ordinal `ω`). -/
noncomputable def omegaSet : ZFSet.{u} := Ordinal.toZFSet Ordinal.omega0.{u}

lemma mem_omegaSet {x : ZFSet.{u}} : x ∈ omegaSet.{u} ↔ ∃ n : ℕ, num n = x := by
  unfold omegaSet num
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, Ordinal.natCast_lt_omega0 n, rfl⟩

lemma num_succ (n : ℕ) : num.{u} (n + 1) = insert (num n) (num n) := by
  unfold num
  rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]

lemma num_zero : num.{u} 0 = ∅ := by
  unfold num; rw [Nat.cast_zero, Ordinal.toZFSet_zero]

lemma num_injective : Function.Injective num.{u} := by
  intro m n h
  unfold num at h
  exact_mod_cast Ordinal.toZFSet_injective h

/-! ### ω-models -/

section Omega
variable {N : Type*} [Lset.Structure N]

/-- membership in an arbitrary `Lset`-structure -/
def Mem (a b : N) : Prop := RelMap memSym ![a, b]

/-- `a` is, in `N`, the `n`-th von Neumann numeral. -/
def IsNumeral : ℕ → N → Prop
  | 0, a => ∀ b, ¬ Mem b a
  | n + 1, a => ∃ b, IsNumeral n b ∧ ∀ c, Mem c a ↔ (Mem c b ∨ c = b)

end Omega

/-- `s = ∅` -/
def isEmpty' {n : ℕ} (s : T n) : F n := ∀' ∼(mem (top n) (up s))

/-- `s = z ∪ {z}` -/
def isSuccOf {n : ℕ} (s z : T n) : F n :=
  ∀' (mem (top n) (up s) ⇔ (mem (top n) (up z) ⊔ Term.bdEqual (top n) (up z)))

/-- `s` is `∅` or a successor `z ∪ {z}` -/
def zeroOrSucc {n : ℕ} (s : T n) : F n :=
  isEmpty' s ⊔ ∃' (mem (top n) (up s) ⊓ isSuccOf (up s) (top n))

/-- `isNat[x₀]` : "`x₀` is a natural number": `x₀` is transitive, linearly ordered by `∈`, and `x₀` and each of
its elements is `∅` or a successor. (Under foundation this defines exactly the finite von Neumann ordinals.) -/
def isNat : F 1 :=
  (∀' (mem (x 1) (x 0) ⟹ ∀' (mem (x 2) (x 1) ⟹ mem (x 2) (x 0)))) ⊓
  (∀' (mem (x 1) (x 0) ⟹ ∀' (mem (x 2) (x 0) ⟹
      (mem (x 1) (x 2) ⊔ Term.bdEqual (x 1) (x 2) ⊔ mem (x 2) (x 1))))) ⊓
  zeroOrSucc (x 0) ⊓
  (∀' (mem (x 1) (x 0) ⟹ zeroOrSucc (x 1)))

/-- `N` is an ω-model of `T`: `N ⊨ T` and every natural number of `N` is a standard numeral. -/
def IsOmegaModel (T : Lset.Theory) (N : Type*) [Lset.Structure N] : Prop :=
  N ⊨ T ∧ ∀ a : N, isNat.Realize (default : Empty → N) ![a] → ∃ n, IsNumeral n a

/-! ### Sanity checks in `ZFSet` -/

section Sanity

lemma mem_zfset (a b : ZFSet.{u}) : Mem a b ↔ a ∈ b := Iff.rfl

/-- In `ZFSet`, the numerals are the finite ordinals. -/
theorem isNumeral_zfset (n : ℕ) (a : ZFSet.{u}) : IsNumeral n a ↔ a = num n := by
  induction n generalizing a with
  | zero =>
    simp only [IsNumeral, mem_zfset, num_zero]
    constructor
    · intro h; ext z; simp [h z]
    · rintro rfl b; exact ZFSet.notMem_empty b
  | succ n ih =>
    simp only [IsNumeral, mem_zfset, ih, num_succ]
    constructor
    · rintro ⟨b, rfl, hb⟩; ext c; rw [hb c, ZFSet.mem_insert_iff]; tauto
    · rintro rfl; exact ⟨num n, rfl, fun c => by rw [ZFSet.mem_insert_iff]; tauto⟩

variable {n : ℕ} {v : Empty → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}

@[simp] lemma realize_isEmpty' (s : T n) :
    (isEmpty' s).Realize v xs ↔ s.realize (Sum.elim v xs) = ∅ := by
  simp only [isEmpty', BoundedFormula.realize_all, BoundedFormula.realize_not, realize_mem, realize_top,
    realize_up, Fin.snoc_last, Fin.snoc_comp_castSucc]
  constructor
  · intro h; ext z; simp [h z]
  · intro h z; rw [h]; exact ZFSet.notMem_empty z

@[simp] lemma realize_isSuccOf (s z : T n) :
    (isSuccOf s z).Realize v xs ↔
      s.realize (Sum.elim v xs) = insert (z.realize (Sum.elim v xs)) (z.realize (Sum.elim v xs)) := by
  simp only [isSuccOf, BoundedFormula.realize_all, BoundedFormula.realize_iff, realize_mem, realize_top,
    realize_up, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Fin.snoc_last,
    Fin.snoc_comp_castSucc]
  constructor
  · intro h; ext t; rw [h t, ZFSet.mem_insert_iff]; tauto
  · intro h t; rw [h, ZFSet.mem_insert_iff]; tauto

@[simp] lemma realize_zeroOrSucc (s : T n) :
    (zeroOrSucc s).Realize v xs ↔
      s.realize (Sum.elim v xs) = ∅ ∨ ∃ z ∈ s.realize (Sum.elim v xs), s.realize (Sum.elim v xs) = insert z z := by
  simp only [zeroOrSucc, BoundedFormula.realize_sup, realize_isEmpty', BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_mem, realize_top, realize_up, realize_isSuccOf, Fin.snoc_last,
    Fin.snoc_comp_castSucc]

lemma mem_num {n : ℕ} {x : ZFSet.{u}} : x ∈ num.{u} n ↔ ∃ m < n, num m = x := by
  unfold num
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 (ha.trans (Ordinal.natCast_lt_omega0 n))
    exact ⟨m, by exact_mod_cast ha, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, by exact_mod_cast hm, rfl⟩

lemma num_zeroOrSucc (n : ℕ) : num.{u} n = ∅ ∨ ∃ z ∈ num.{u} n, num.{u} n = insert z z := by
  rcases n with _ | m
  · exact Or.inl num_zero
  · refine Or.inr ⟨num m, ?_, num_succ m⟩
    rw [num_succ]; exact ZFSet.mem_insert _ _

/-- In `ZFSet`, `isNat` defines exactly the natural numbers. -/
theorem isNat_zfset (a : ZFSet.{u}) : isNat.Realize (default : Empty → ZFSet.{u}) ![a] ↔ a ∈ omegaSet.{u} := by
  simp only [isNat, BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_mem, realize_x, realize_zeroOrSucc]
  simp only [Fin.snoc]
  simp
  rw [mem_omegaSet]
  constructor
  · rintro ⟨⟨⟨htr, hlin⟩, hzs⟩, hall⟩
    have hord : a.IsOrdinal := by
      rw [ZFSet.isOrdinal_iff_trichotomous]
      refine ⟨fun y hy z hz => htr y hy z hz, ⟨fun ⟨y, hy⟩ ⟨z, hz⟩ h1 h2 => ?_⟩⟩
      rcases hlin y hy z hz with (h | h) | h
      · exact absurd h h1
      · exact Subtype.ext h
      · exact absurd h h2
    have hrk := hord.toZFSet_rank_eq
    set o := a.rank with ho
    by_contra hnot
    have hω : Ordinal.omega0 ≤ o := by
      by_contra hlt
      push Not at hlt
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hlt
      exact hnot ⟨m, by rw [← hrk, hm]; rfl⟩
    have hsub : omegaSet.{u} ⊆ a := by
      rw [← hrk]; exact Ordinal.toZFSet_subset_toZFSet_iff.2 hω
    have hzsω : omegaSet.{u} = ∅ ∨ ∃ z ∈ omegaSet.{u}, omegaSet.{u} = insert z z := by
      rcases (ZFSet.IsOrdinal.subset_iff_eq_or_mem (ZFSet.isOrdinal_toZFSet _) hord).1 hsub with h | h
      · rw [omegaSet, h]; exact hzs
      · exact hall _ h
    rcases hzsω with h | ⟨z, hz, h⟩
    · have : num.{u} 0 ∈ omegaSet.{u} := mem_omegaSet.2 ⟨0, rfl⟩
      rw [h] at this; exact ZFSet.notMem_empty _ this
    · obtain ⟨m, rfl⟩ := mem_omegaSet.1 hz
      rw [← num_succ] at h
      have : num.{u} (m + 1) ∈ omegaSet.{u} := mem_omegaSet.2 ⟨m + 1, rfl⟩
      rw [← h] at this
      exact ZFSet.mem_irrefl _ this
  · rintro ⟨n, rfl⟩
    have hord : (num.{u} n).IsOrdinal := ZFSet.isOrdinal_toZFSet _
    refine ⟨⟨⟨fun y hy z hz => hord.mem_trans hz hy, fun y hy z hz => ?_⟩, num_zeroOrSucc n⟩, fun y hy => ?_⟩
    · exact or_assoc.2 (ZFSet.IsOrdinal.mem_trichotomous (hord.mem hy) (hord.mem hz))
    · obtain ⟨m, -, rfl⟩ := mem_num.1 hy
      exact num_zeroOrSucc m

end Sanity

end SetLang
