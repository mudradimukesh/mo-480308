import Constructible
import Mathlib.Computability.TuringDegree

/-!
# Chunk 5: sharps (`0#`, `A#`), computed inside a transitive class

Part 2 of the question needs `0#` *as computed inside a transitive model* `M ⊨ ZFC + V = L[0#]` (a countable
transitive model can take a fake real for `0#`), and the true `0#` for the hypotheses. So everything here is
relative to a transitive class `W`; `W = Set.univ` gives the notions of `V` (Lean's universe of sets).

* `IsFunSet f a b`, `IsBijSet f a b` : set-coded functions and bijections (graphs made of Kuratowski pairs).
* `IsCardIn W κ` : `κ` is a cardinal in `W`.  `alephIn W n` : `ℵₙ` of `W`.  `alephOmegaIn W` : `ℵ_ω` of `W`.
* `godelA` : a primitive recursive Gödel numbering of the formulas of `LsetA`.
* `sharpIn W A` : `A#` computed in `W`, i.e. the set of codes of formulas `φ(v₁,…,vₙ)` with
  `L_{ℵ_ω}[A] ⊨ φ[ℵ₁, …, ℵₙ]`, all computed in `W` (Jech, *Set Theory*, ch. 18: this is `0#` when `0#` exists,
  because the uncountable cardinals are Silver indiscernibles; the same holds for `A#` with `A` a real).
* `SharpExistsIn W A` : "`A#` exists" in `W`, by the set-sized embedding criterion (Kanamori, *The Higher
  Infinite*, Thm 21.1(c), relativized to `A`): for some limit ordinals `α, β` there is, in `W`, an elementary
  `j : L_α[A] → L_β[A]` whose critical point `κ` satisfies `κ < |α|` (cardinality computed in `W`).
* `realToSet r` : a real as a subset of `ω`.  `charPF r` : its characteristic function (for Turing reducibility).
-/

namespace SetLang

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

/-! ### Set-coded functions -/

/-- `f` is the graph of a function from `a` to `b`. -/
def IsFunSet (f a b : ZFSet.{u}) : Prop :=
  (∀ p ∈ f, ∃ z ∈ a, ∃ y ∈ b, p = ZFSet.pair z y) ∧ ∀ z ∈ a, ∃! y, ZFSet.pair z y ∈ f

/-- `f` is the graph of a bijection from `a` onto `b`. -/
def IsBijSet (f a b : ZFSet.{u}) : Prop :=
  IsFunSet f a b ∧ (∀ z z' y, ZFSet.pair z y ∈ f → ZFSet.pair z' y ∈ f → z = z') ∧
    ∀ y ∈ b, ∃ z, ZFSet.pair z y ∈ f

/-! ### Cardinals computed in a class -/

/-- `κ` is a cardinal in `W`: `κ ∈ W`, and no bijection in `W` maps a smaller ordinal onto `κ`. -/
def IsCardIn (W : Set ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  κ.toZFSet ∈ W ∧ ∀ α < κ, ∀ f ∈ W, ¬ IsBijSet f α.toZFSet κ.toZFSet

/-- `ℵₙ` computed in `W`: `ℵ₀ = ω`, and `ℵₙ₊₁` is the least cardinal of `W` above `ℵₙ`. -/
noncomputable def alephIn (W : Set ZFSet.{u}) : ℕ → Ordinal.{u}
  | 0 => Ordinal.omega0
  | n + 1 => sInf {κ | alephIn W n < κ ∧ IsCardIn W κ}

/-- `ℵ_ω` computed in `W`. -/
noncomputable def alephOmegaIn (W : Set ZFSet.{u}) : Ordinal.{u} := ⨆ n : ℕ, alephIn W n

/-- `|α| > κ` in `W`: no bijection in `W` maps an ordinal `γ ≤ κ` onto `α`. -/
def CardGtIn (W : Set ZFSet.{u}) (α κ : Ordinal.{u}) : Prop :=
  ∀ γ ≤ κ, ∀ g ∈ W, ¬ IsBijSet g γ.toZFSet α.toZFSet

/-! ### Gödel numbering of `LsetA` formulas -/

/-- code of a term (terms are variables only) -/
def codeTermA {n : ℕ} : LsetA.Term (Empty ⊕ Fin n) → ℕ
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => i.val
  | .func f _ => (show Empty from f).elim

/-- code of an atomic relation -/
def codeRelA {n l : ℕ} (R : LsetA.Relations l) (ts : Fin l → LsetA.Term (Empty ⊕ Fin n)) : ℕ :=
  match l, (show RelA l from R), ts with
  | _, RelA.mem, ts => 2 * Nat.pair (codeTermA (ts 0)) (codeTermA (ts 1))
  | _, RelA.pred, ts => 2 * codeTermA (ts 0) + 1

/-- Gödel number of a bounded formula (primitive recursive, tags `0 … 4` mod `5`). -/
def godelA : {n : ℕ} → LsetA.BoundedFormula Empty n → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => 5 * Nat.pair (codeTermA t₁) (codeTermA t₂) + 1
  | _, .rel R ts => 5 * codeRelA R ts + 2
  | _, .imp φ ψ => 5 * Nat.pair (godelA φ) (godelA ψ) + 3
  | _, .all φ => 5 * godelA φ + 4

/-- Gödel number of a formula with `n` free variables. -/
def codeA (n : ℕ) (φ : LsetA.BoundedFormula Empty n) : ℕ := Nat.pair n (godelA φ)

/-! ### Sharps -/

/-- an element of `X`, as an element of the `LsetA`-structure `(X, ∈, A)` -/
def mkA (A X z : ZFSet.{u}) (h : z ∈ X) : EltsA A X := ⟨z, h⟩

/-- `A#` computed in `W`: codes of the formulas `φ(v₁, …, vₙ)` with `L_{ℵ_ω}[A] ⊨ φ[ℵ₁, …, ℵₙ]`. -/
def sharpIn (W : Set ZFSet.{u}) (A : ZFSet.{u}) : Set ℕ :=
  {c | ∃ (n : ℕ) (φ : LsetA.BoundedFormula Empty n)
      (h : ∀ i : Fin n, (alephIn W (i.val + 1)).toZFSet ∈ LA A (alephOmegaIn W)),
      c = codeA n φ ∧
      φ.Realize default (fun i => mkA A (LA A (alephOmegaIn W)) _ (h i))}

/-- `f` (a set) is an elementary embedding `L_α[A] → L_β[A]` for the language `LsetA`. -/
def IsElemSet (A f : ZFSet.{u}) (α β : Ordinal.{u}) : Prop :=
  IsFunSet f (LA A α) (LA A β) ∧
  ∀ (n : ℕ) (φ : LsetA.BoundedFormula Empty n) (zs ys : Fin n → ZFSet.{u})
    (hz : ∀ i, zs i ∈ LA A α) (hy : ∀ i, ys i ∈ LA A β), (∀ i, ZFSet.pair (zs i) (ys i) ∈ f) →
    (φ.Realize default (fun i => mkA A (LA A α) (zs i) (hz i)) ↔
      φ.Realize default (fun i => mkA A (LA A β) (ys i) (hy i)))

/-- `κ` is the critical point of `f`: `f` fixes every ordinal below `κ` and moves `κ`. -/
def IsCritSet (f : ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  (∀ γ < κ, ZFSet.pair γ.toZFSet γ.toZFSet ∈ f) ∧ ∃ y, y ≠ κ.toZFSet ∧ ZFSet.pair κ.toZFSet y ∈ f

/-- "`A#` exists", computed in `W` (Kanamori Thm 21.1(c), relativized to `A`). -/
def SharpExistsIn (W : Set ZFSet.{u}) (A : ZFSet.{u}) : Prop :=
  ∃ (α β κ : Ordinal.{u}) (f : ZFSet.{u}), Order.IsSuccLimit α ∧ Order.IsSuccLimit β ∧ f ∈ W ∧
    IsElemSet A f α β ∧ IsCritSet f κ ∧ κ < α ∧ CardGtIn W α κ

/-! ### Reals as sets, Turing reducibility -/

/-- A real `r ⊆ ℕ` as the set `{num n | n ∈ r} ⊆ ω`. -/
noncomputable def realToSet (r : Set ℕ) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ n ∈ r, z = num n) omegaSet

/-- The characteristic function of a real, as a partial function (for Turing reducibility). -/
noncomputable def charPF (r : Set ℕ) : ℕ →. ℕ := by
  classical exact fun n => Part.some (if n ∈ r then 1 else 0)

/-- `r` is computable from `s`. -/
def ComputableFrom (r s : Set ℕ) : Prop := TuringReducible (charPF r) (charPF s)

/-! ### Sanity checks -/

lemma num_mem_omegaSet (n : ℕ) : num.{u} n ∈ omegaSet.{u} := mem_omegaSet.2 ⟨n, rfl⟩

/-- `realToSet` and `realOf` are inverse. -/
theorem realOf_realToSet (r : Set ℕ) : realOf (realToSet.{u} r) = r := by
  ext n
  simp only [realOf, realToSet, Set.mem_ofPred_eq, ZFSet.mem_sep]
  constructor
  · rintro ⟨-, m, hm, he⟩
    rw [num_injective he]; exact hm
  · intro hn; exact ⟨num_mem_omegaSet n, n, hn, rfl⟩

theorem realToSet_subset (r : Set ℕ) : realToSet.{u} r ⊆ omegaSet.{u} := fun _ hz =>
  (ZFSet.mem_sep.1 hz).1

/-- Every real is computable from itself. -/
example (r : Set ℕ) : ComputableFrom r r := RecursiveIn.oracle _ (Set.mem_singleton _)

/-- The Gödel numbering distinguishes `⊥` from atomic formulas. -/
example (n : ℕ) (t₁ t₂ : LsetA.Term (Empty ⊕ Fin n)) :
    godelA (BoundedFormula.falsum : LsetA.BoundedFormula Empty n) ≠ godelA (BoundedFormula.equal t₁ t₂) := by
  simp [godelA]

end SetLang
