import Sharps

/-!
# Chunk 6: Woodin cardinals and (boldface) Δ¹₂ determinacy, in `V` (Lean's universe of sets)

* `IsElemEmb j M` : `j : V → M` is an elementary embedding into the transitive class `M` (`j` an arbitrary function;
  in Lean this plays the role of a class, as in Morse–Kelley set theory).
* `IsWoodin δ` : for every function `f : δ → δ` (coded as a set) there is `κ < δ` with `f[κ] ⊆ κ` and an elementary
  `j : V → M` with critical point `κ` and `V_{j(f)(κ)} ⊆ M` (Kanamori, *The Higher Infinite*, §26). The definition
  by extenders is equivalent; with Lean functions the embedding formulation is the natural one.
* Games: `Strategy`, `playI`, `IsDetermined A` for `A ⊆ ℕ^ℕ` (player I moves at even stages, I wins iff the play is
  in `A`).
* `IsBoldSigma n A`, `IsBoldPi n A` : `A ⊆ ℕ^ℕ` is boldface Σ¹ₙ / Π¹ₙ: defined over all reals by a Σ¹ₙ / Π¹ₙ
  formula of second-order arithmetic from the graph of `x` and one real parameter.
* `Delta12Determinacy` : every boldface Δ¹₂ subset of `ℕ^ℕ` is determined.
-/

namespace SetLang

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

/-! ### Woodin cardinals -/

/-- an element of a class, as an element of the structure `Elts M` -/
def mkE (M : Set ZFSet.{u}) (z : ZFSet.{u}) (h : z ∈ M) : Elts M := ⟨z, h⟩

/-- `j : V → M` is an elementary embedding into the transitive class `M` (all formulas, all parameters). -/
def IsElemEmb (j : ZFSet.{u} → ZFSet.{u}) (M : Set ZFSet.{u}) : Prop :=
  IsTransitiveClass M ∧ ∃ h : ∀ x, j x ∈ M,
    ∀ (n : ℕ) (φ : Lset.BoundedFormula Empty n) (xs : Fin n → ZFSet.{u}),
      φ.Realize default xs ↔ φ.Realize default (fun i => mkE M (j (xs i)) (h _))

/-- `j` has critical point `κ`: it fixes the ordinals below `κ` and moves `κ`. -/
def HasCrit (j : ZFSet.{u} → ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  (∀ γ < κ, j γ.toZFSet = γ.toZFSet) ∧ j κ.toZFSet ≠ κ.toZFSet

/-- The value at `z` of a set-coded function `g` (the unique `y` with `⟨z, y⟩ ∈ g`, if any). -/
noncomputable def appSet (g z : ZFSet.{u}) : ZFSet.{u} := by
  classical exact if h : ∃ y, ZFSet.pair z y ∈ g then Classical.choose h else ∅

/-- `δ` is a Woodin cardinal. -/
def IsWoodin (δ : Ordinal.{u}) : Prop :=
  ∀ f : ZFSet.{u}, IsFunSet f δ.toZFSet δ.toZFSet →
    ∃ κ < δ, (∀ γ < κ, ∃ γ' < κ, ZFSet.pair γ.toZFSet γ'.toZFSet ∈ f) ∧
      ∃ (j : ZFSet.{u} → ZFSet.{u}) (M : Set ZFSet.{u}), IsElemEmb j M ∧ HasCrit j κ ∧
        ∀ z, z ∈ ZFSet.vonNeumann (appSet (j f) κ.toZFSet).rank → z ∈ M

/-- There is a Woodin cardinal. -/
def ExistsWoodin : Prop := ∃ δ : Ordinal.{u}, IsWoodin δ

/-! ### Games and determinacy -/

/-- A strategy: the next move as a function of the finite play so far. -/
abbrev Strategy := List ℕ → ℕ

/-- The play in which player I follows `σ` (moves at even positions) and player II plays `y` (odd positions). -/
def playI (σ : Strategy) (y : ℕ → ℕ) : ℕ → ℕ := fun n =>
  Nat.rec (motive := fun _ => List ℕ) [] (fun k l => l ++ [if k % 2 = 0 then σ l else y (k / 2)]) (n + 1)
    |>.getLast?.getD 0

/-- The play in which player II follows `τ` and player I plays `x`. -/
def playII (τ : Strategy) (x : ℕ → ℕ) : ℕ → ℕ := fun n =>
  Nat.rec (motive := fun _ => List ℕ) [] (fun k l => l ++ [if k % 2 = 0 then x (k / 2) else τ l]) (n + 1)
    |>.getLast?.getD 0

/-- The game with payoff `A` (player I wins iff the play lies in `A`) is determined. -/
def IsDetermined (A : Set (ℕ → ℕ)) : Prop :=
  (∃ σ : Strategy, ∀ y, playI σ y ∈ A) ∨ (∃ τ : Strategy, ∀ x, playII τ x ∉ A)

/-- the graph `{⟨n, x n⟩}` of `x : ℕ → ℕ`, as a real (via Cantor pairing) -/
def graphReal (x : ℕ → ℕ) : Set ℕ := {m | ∃ n, m = Nat.pair n (x n)}

/-- boldface Σ¹ₙ (`b = true`) / Π¹ₙ (`b = false`) subsets of `ℕ^ℕ` -/
def IsBold (b : Bool) (n : ℕ) (A : Set (ℕ → ℕ)) : Prop :=
  ∃ (φ : SOA 0 2) (p : Set ℕ), IsSigPi b n φ ∧ ∀ x, x ∈ A ↔ φ.Sat Set.univ ![] ![graphReal x, p]

/-- Δ¹₂ determinacy: every boldface Δ¹₂ subset of `ℕ^ℕ` is determined. -/
def Delta12Determinacy : Prop :=
  ∀ A : Set (ℕ → ℕ), IsBold true 2 A → IsBold false 2 A → IsDetermined A

/-! ### Sanity checks -/

/-- Player I's moves in `playI σ y` follow the strategy (first move). -/
example (σ : Strategy) (y : ℕ → ℕ) : playI σ y 0 = σ [] := by
  simp [playI]

/-- Player II's first move in `playI σ y` is `y 0`. -/
example (σ : Strategy) (y : ℕ → ℕ) : playI σ y 1 = y 0 := by
  simp [playI]

/-- The empty payoff set is determined (player II wins with any strategy). -/
example : IsDetermined ∅ := Or.inr ⟨fun _ => 0, fun _ h => h⟩

end SetLang
