import Models

/-!
# Chunk 3: reals, second-order arithmetic, and lightface Σ¹ₙ / Π¹ₙ / Δ¹ₙ definability in a class

* A *real* is a subset of `ℕ` (equivalently a subset of `ω`; `realOf x = {n | num n ∈ x}`).
* `SOA a s` : formulas of second-order arithmetic with `a` number variables and `s` set variables (de Bruijn
  levels), built from `xᵢ = 0`, `xⱼ = S xᵢ`, `xᵢ + xⱼ = xₖ`, `xᵢ · xⱼ = xₖ`, `xᵢ = xⱼ`, `xᵢ ∈ Xⱼ`, `⊥`, `→`,
  `∀` over numbers and `∀` over sets.
* `SOA.Sat R φ ns Xs` : truth when set quantifiers range over the family of reals `R` (numbers are standard).
* `IsSigma n φ`, `IsPi n φ` : the lightface classes Σ¹ₙ, Π¹ₙ (arithmetical formulas are in every class;
  `Σ¹ₙ₊₁ = ∃X Π¹ₙ`, `Π¹ₙ₊₁ = ∀X Σ¹ₙ`).
* `realsOf W` : the reals of a class `W`, i.e. `{realOf x | x ∈ W, x ⊆ ω}`.
* `IsDeltaIn n W r` : the real `r` is Δ¹ₙ in `W`: it is defined (with no parameters) in the reals of `W` both by a
  Σ¹ₙ and by a Π¹ₙ formula. For transitive models and inner models, number quantifiers are absolute, so this is
  the internal notion.
-/

namespace SetLang

universe u

/-- The real coded by a set `x` (its intersection with `ω`, read through the numerals). -/
def realOf (x : ZFSet.{u}) : Set ℕ := {n | num n ∈ x}

/-- Formulas of second-order arithmetic with `a` number variables and `s` set variables. -/
inductive SOA : ℕ → ℕ → Type
  | zero {a s : ℕ} (i : Fin a) : SOA a s
  | succ {a s : ℕ} (i j : Fin a) : SOA a s
  | add {a s : ℕ} (i j k : Fin a) : SOA a s
  | mul {a s : ℕ} (i j k : Fin a) : SOA a s
  | eq {a s : ℕ} (i j : Fin a) : SOA a s
  | mem {a s : ℕ} (i : Fin a) (X : Fin s) : SOA a s
  | falsum {a s : ℕ} : SOA a s
  | imp {a s : ℕ} (φ ψ : SOA a s) : SOA a s
  | allN {a s : ℕ} (φ : SOA (a + 1) s) : SOA a s
  | allS {a s : ℕ} (φ : SOA a (s + 1)) : SOA a s

namespace SOA

variable {a s : ℕ}

/-- negation -/
def neg (φ : SOA a s) : SOA a s := imp φ falsum
/-- existential set quantifier -/
def exS (φ : SOA a (s + 1)) : SOA a s := neg (allS (neg φ))
/-- existential number quantifier -/
def exN (φ : SOA (a + 1) s) : SOA a s := neg (allN (neg φ))

/-- Truth, with set quantifiers ranging over `R`. -/
def Sat (R : Set (Set ℕ)) : {a s : ℕ} → SOA a s → (Fin a → ℕ) → (Fin s → Set ℕ) → Prop
  | _, _, zero i, ns, _ => ns i = 0
  | _, _, succ i j, ns, _ => ns j = ns i + 1
  | _, _, add i j k, ns, _ => ns i + ns j = ns k
  | _, _, mul i j k, ns, _ => ns i * ns j = ns k
  | _, _, eq i j, ns, _ => ns i = ns j
  | _, _, mem i X, ns, Xs => ns i ∈ Xs X
  | _, _, falsum, _, _ => False
  | _, _, imp φ ψ, ns, Xs => Sat R φ ns Xs → Sat R ψ ns Xs
  | _, _, allN φ, ns, Xs => ∀ m : ℕ, Sat R φ (Fin.snoc ns m) Xs
  | _, _, allS φ, ns, Xs => ∀ X ∈ R, Sat R φ ns (Fin.snoc Xs X)

/-- arithmetical: no set quantifier -/
def IsArith : {a s : ℕ} → SOA a s → Prop
  | _, _, imp φ ψ => IsArith φ ∧ IsArith ψ
  | _, _, allN φ => IsArith φ
  | _, _, allS _ => False
  | _, _, _ => True

end SOA

open SOA

/-- `IsSigPi true n φ` : `φ` is Σ¹ₙ; `IsSigPi false n φ` : `φ` is Π¹ₙ. -/
inductive IsSigPi : Bool → ℕ → {a s : ℕ} → SOA a s → Prop
  | arith {b : Bool} {n a s : ℕ} {φ : SOA a s} : IsArith φ → IsSigPi b n φ
  | ex {n a s : ℕ} {φ : SOA a (s + 1)} : IsSigPi false n φ → IsSigPi true (n + 1) (exS φ)
  | all {n a s : ℕ} {φ : SOA a (s + 1)} : IsSigPi true n φ → IsSigPi false (n + 1) (allS φ)

/-- Σ¹ₙ -/
abbrev IsSigma (n : ℕ) {a s : ℕ} (φ : SOA a s) : Prop := IsSigPi true n φ
/-- Π¹ₙ -/
abbrev IsPi (n : ℕ) {a s : ℕ} (φ : SOA a s) : Prop := IsSigPi false n φ

/-- The reals of a class `W`. -/
def realsOf (W : Set ZFSet.{u}) : Set (Set ℕ) :=
  {X | ∃ x ∈ W, x ⊆ omegaSet.{u} ∧ realOf x = X}

/-- The real `r` is lightface Δ¹ₙ in the class `W`: some Σ¹ₙ formula and some Π¹ₙ formula, in one free number
variable and no parameters, both define `r` when set quantifiers range over the reals of `W`. -/
def IsDeltaIn (n : ℕ) (W : Set ZFSet.{u}) (r : Set ℕ) : Prop :=
  ∃ φ ψ : SOA 1 0, IsSigma n φ ∧ IsPi n ψ ∧
    ∀ m : ℕ, (m ∈ r ↔ φ.Sat (realsOf W) ![m] ![]) ∧ (m ∈ r ↔ ψ.Sat (realsOf W) ![m] ![])

/-! ### Sanity checks -/

/-- `∅` is Δ¹ₙ in every class (defined by `⊥`). -/
example (n : ℕ) (W : Set ZFSet.{u}) : IsDeltaIn n W ∅ :=
  ⟨falsum, falsum, IsSigPi.arith trivial, IsSigPi.arith trivial, fun m => by simp [Sat]⟩

/-- The even numbers are Δ¹ₙ in every class (`∃k, k + k = x₀`, arithmetical). -/
example (n : ℕ) (W : Set ZFSet.{u}) : IsDeltaIn n W {m | Even m} := by
  refine ⟨exN (add 1 1 0), exN (add 1 1 0), IsSigPi.arith ?_, IsSigPi.arith ?_, fun m => ?_⟩
  · simp [exN, neg, IsArith]
  · simp [exN, neg, IsArith]
  · have : (m ∈ {m | Even m}) ↔ (exN (add 1 1 0) : SOA 1 0).Sat (realsOf W) ![m] ![] := by
      simp only [exN, neg, Sat, Set.mem_ofPred_eq, Even]
      constructor
      · rintro ⟨k, rfl⟩ h; exact h k (by simp [Fin.snoc])
      · intro h; by_contra hne; apply h; intro k hk; apply hne; exact ⟨k, by simpa [Fin.snoc] using hk.symm⟩
    exact ⟨this, this⟩

/-- A Σ¹₂ example shape: `∃X ∀Y (x₀ ∈ X)` is Σ¹₂. -/
example : IsSigma 2 (exS (allS (SOA.mem 0 0)) : SOA 1 0) :=
  IsSigPi.ex (IsSigPi.all (IsSigPi.arith trivial))

end SetLang
