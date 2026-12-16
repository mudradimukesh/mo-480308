import Mathlib.ModelTheory.Semantics
import Mathlib.SetTheory.ZFC.Basic

/-!
# Chunk 1: the language of set theory, and ZFC / ZFC without power set as first-order theories

* `Lset` : the first-order language with a single binary relation symbol `∈` (equality is built in).
* `ZFC` : extensionality, foundation, pairing, union, infinity, power set, the separation scheme,
  the replacement scheme, and choice (every set of nonempty pairwise disjoint sets has a choice set).
* `ZFCminus` : ZFC without power set in the form of Gitman–Hamkins–Johnstone ("What is the theory ZFC
  without power set?", 2016): replacement is strengthened to collection, and choice to the
  well-ordering principle. (Without power set these strengthenings are not provable from the weak forms.)
* `ZFCminusRepl` : the naive "ZFC minus the power set axiom" (replacement and choice-set AC kept).

Variables are de Bruijn *levels*: in a formula with `n` bound variables, `&0` is the outermost one.
-/

namespace SetLang

open FirstOrder FirstOrder.Language

/-- The single relation symbol of set theory. -/
inductive Rel : ℕ → Type
  | mem : Rel 2

/-- The language of set theory: no function symbols, one binary relation `∈`. -/
def Lset : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

/-- Terms of `Lset` with `n` bound variables (and no free variables). -/
abbrev T (n : ℕ) := Lset.Term (Empty ⊕ Fin n)
/-- Formulas of `Lset` with `n` bound variables (and no free variables). -/
abbrev F (n : ℕ) := Lset.BoundedFormula Empty n

/-- the relation symbol `∈` of `Lset` -/
def memSym : Lset.Relations 2 := Rel.mem

/-- `s ∈ t`. -/
def mem {n : ℕ} (s t : T n) : F n := Relations.boundedFormula₂ memSym s t

/-- the bound variable of level `i` -/
def x {n : ℕ} (i : Fin n) : T n := Term.var (Sum.inr i)

/-- the variable bound by the innermost quantifier, seen from inside it -/
def top (n : ℕ) : T (n + 1) := x (Fin.last n)

/-- a term moved under one more quantifier (levels do not change) -/
def up {n : ℕ} (t : T n) : T (n + 1) := t.relabel (Sum.map id Fin.castSucc)

/-! ### Helper formulas (used by the axioms that need ordered pairs) -/

/-- `w = {a}` -/
def isSing {n : ℕ} (w a : T n) : F n := ∀' (mem (top n) (up w) ⇔ Term.bdEqual (top n) (up a))

/-- `w = {a, b}` -/
def isDoub {n : ℕ} (w a b : T n) : F n :=
  ∀' (mem (top n) (up w) ⇔ (Term.bdEqual (top n) (up a) ⊔ Term.bdEqual (top n) (up b)))

/-- `p = ⟨a, b⟩ = {{a}, {a, b}}` (Kuratowski pair) -/
def isPair {n : ℕ} (p a b : T n) : F n :=
  ∀' (mem (top n) (up p) ⇔ (isSing (top n) (up a) ⊔ isDoub (top n) (up a) (up b)))

/-- `⟨a, b⟩ ∈ r` -/
def inRel {n : ℕ} (r a b : T n) : F n := ∃' (mem (top n) (up r) ⊓ isPair (top n) (up a) (up b))

/-! ### The axioms -/

/-- Extensionality: `∀x ∀y (∀z (z ∈ x ↔ z ∈ y) → x = y)`. -/
def extensionality : Lset.Sentence :=
  ∀' ∀' ((∀' (mem (x 2) (x 0) ⇔ mem (x 2) (x 1))) ⟹ Term.bdEqual (x 0) (x 1))

/-- Foundation: `∀x (∃y y ∈ x → ∃y (y ∈ x ∧ ∀z (z ∈ y → z ∉ x)))`. -/
def foundation : Lset.Sentence :=
  ∀' ((∃' mem (x 1) (x 0)) ⟹ ∃' (mem (x 1) (x 0) ⊓ ∀' (mem (x 2) (x 1) ⟹ ∼(mem (x 2) (x 0)))))

/-- Pairing: `∀x ∀y ∃z (x ∈ z ∧ y ∈ z)`. -/
def pairing : Lset.Sentence := ∀' ∀' ∃' (mem (x 0) (x 2) ⊓ mem (x 1) (x 2))

/-- Union: `∀x ∃u ∀y ∀z (z ∈ y ∧ y ∈ x → z ∈ u)`. -/
def union : Lset.Sentence := ∀' ∃' ∀' ∀' ((mem (x 3) (x 2) ⊓ mem (x 2) (x 0)) ⟹ mem (x 3) (x 1))

/-- Infinity: `∃x (∃e (e ∈ x ∧ ∀z z ∉ e) ∧ ∀y (y ∈ x → ∃s (s ∈ x ∧ ∀z (z ∈ s ↔ z ∈ y ∨ z = y))))`. -/
def infinity : Lset.Sentence :=
  ∃' ((∃' (mem (x 1) (x 0) ⊓ ∀' ∼(mem (x 2) (x 1)))) ⊓
    ∀' (mem (x 1) (x 0) ⟹
      ∃' (mem (x 2) (x 0) ⊓ ∀' (mem (x 3) (x 2) ⇔ (mem (x 3) (x 1) ⊔ Term.bdEqual (x 3) (x 1))))))

/-- Power set: `∀x ∃p ∀y (∀z (z ∈ y → z ∈ x) → y ∈ p)`. -/
def powerSet : Lset.Sentence := ∀' ∃' ∀' ((∀' (mem (x 3) (x 2) ⟹ mem (x 3) (x 0))) ⟹ mem (x 2) (x 1))

/-- Separation for `φ(w₁..w_k, x, z)` (levels: parameters `0..k-1`, `x = k`, `z = k+1`):
`∀w ∀x ∃y ∀z (z ∈ y ↔ z ∈ x ∧ φ)`. -/
def separation {k : ℕ} (φ : F (k + 2)) : Lset.Sentence :=
  BoundedFormula.alls (∀' ∃' ∀' (mem (x ⟨k + 2, by omega⟩) (x ⟨k + 1, by omega⟩) ⇔
    (mem (x ⟨k + 2, by omega⟩) (x ⟨k, by omega⟩) ⊓ φ.liftAt 1 (k + 1))))

/-- Replacement for `φ(w₁..w_k, u, v)` (levels: parameters `0..k-1`, `u = k`, `v = k+1`):
`∀w ∀x (∀u (u ∈ x → ∃v (φ(u,v) ∧ ∀v' (φ(u,v') → v' = v))) → ∃y ∀u (u ∈ x → ∃v (v ∈ y ∧ φ(u,v))))`. -/
def replacement {k : ℕ} (φ : F (k + 2)) : Lset.Sentence :=
  BoundedFormula.alls (∀'
    ((∀' (mem (x ⟨k + 1, by omega⟩) (x ⟨k, by omega⟩) ⟹
        ∃' (φ.liftAt 1 k ⊓ ∀' ((φ.liftAt 1 k).liftAt 1 (k + 2) ⟹
          Term.bdEqual (x ⟨k + 3, by omega⟩) (x ⟨k + 2, by omega⟩))))) ⟹
      ∃' ∀' (mem (x ⟨k + 2, by omega⟩) (x ⟨k, by omega⟩) ⟹
        ∃' (mem (x ⟨k + 3, by omega⟩) (x ⟨k + 1, by omega⟩) ⊓ φ.liftAt 2 k))))

/-- Collection for `φ(w₁..w_k, u, v)`:
`∀w ∀x (∀u (u ∈ x → ∃v φ(u,v)) → ∃y ∀u (u ∈ x → ∃v (v ∈ y ∧ φ(u,v))))`. -/
def collection {k : ℕ} (φ : F (k + 2)) : Lset.Sentence :=
  BoundedFormula.alls (∀'
    ((∀' (mem (x ⟨k + 1, by omega⟩) (x ⟨k, by omega⟩) ⟹ ∃' φ.liftAt 1 k)) ⟹
      ∃' ∀' (mem (x ⟨k + 2, by omega⟩) (x ⟨k, by omega⟩) ⟹
        ∃' (mem (x ⟨k + 3, by omega⟩) (x ⟨k + 1, by omega⟩) ⊓ φ.liftAt 2 k))))

/-- Choice (choice-set form): every set `x` of nonempty, pairwise disjoint sets has a set `c` meeting each
member of `x` in exactly one point:
`∀x ((∀y ∈ x ∃z z ∈ y) ∧ (∀y ∈ x ∀y' ∈ x (y ≠ y' → ∀z (z ∈ y → z ∉ y'))) →
  ∃c ∀y ∈ x ∃z (z ∈ y ∧ z ∈ c ∧ ∀z' (z' ∈ y ∧ z' ∈ c → z' = z)))`. -/
def choice : Lset.Sentence :=
  ∀' (((∀' (mem (x 1) (x 0) ⟹ ∃' mem (x 2) (x 1))) ⊓
      (∀' (mem (x 1) (x 0) ⟹ ∀' (mem (x 2) (x 0) ⟹
        (∼(Term.bdEqual (x 1) (x 2)) ⟹ ∀' (mem (x 3) (x 1) ⟹ ∼(mem (x 3) (x 2)))))))) ⟹
    ∃' ∀' (mem (x 2) (x 0) ⟹
      ∃' (mem (x 3) (x 2) ⊓ mem (x 3) (x 1) ⊓
        ∀' ((mem (x 4) (x 2) ⊓ mem (x 4) (x 1)) ⟹ Term.bdEqual (x 4) (x 3)))))

/-- Well-ordering principle: every set `x` carries a relation `r` (a set of Kuratowski pairs) that strictly
well-orders it: irreflexive, transitive and connected on `x`, and every nonempty subset of `x` has an
`r`-minimal element. -/
def wellOrdering : Lset.Sentence :=
  ∀' ∃'
    ((∀' (mem (x 2) (x 0) ⟹ ∼(inRel (x 1) (x 2) (x 2)))) ⊓
     (∀' (mem (x 2) (x 0) ⟹ ∀' (mem (x 3) (x 0) ⟹ ∀' (mem (x 4) (x 0) ⟹
        ((inRel (x 1) (x 2) (x 3) ⊓ inRel (x 1) (x 3) (x 4)) ⟹ inRel (x 1) (x 2) (x 4)))))) ⊓
     (∀' (mem (x 2) (x 0) ⟹ ∀' (mem (x 3) (x 0) ⟹
        (∼(Term.bdEqual (x 2) (x 3)) ⟹ (inRel (x 1) (x 2) (x 3) ⊔ inRel (x 1) (x 3) (x 2)))))) ⊓
     (∀' (((∀' (mem (x 3) (x 2) ⟹ mem (x 3) (x 0))) ⊓ ∃' mem (x 3) (x 2)) ⟹
        ∃' (mem (x 3) (x 2) ⊓ ∀' (mem (x 4) (x 2) ⟹ ∼(inRel (x 1) (x 4) (x 3)))))))

/-- The axioms of ZF other than power set that are single sentences. -/
def baseAxioms : Lset.Theory := {extensionality, foundation, pairing, union, infinity}

/-- All instances of the separation scheme. -/
def separationScheme : Lset.Theory := {σ | ∃ (k : ℕ) (φ : F (k + 2)), σ = separation φ}
/-- All instances of the replacement scheme. -/
def replacementScheme : Lset.Theory := {σ | ∃ (k : ℕ) (φ : F (k + 2)), σ = replacement φ}
/-- All instances of the collection scheme. -/
def collectionScheme : Lset.Theory := {σ | ∃ (k : ℕ) (φ : F (k + 2)), σ = collection φ}

/-- ZFC. -/
def ZFC : Lset.Theory := baseAxioms ∪ {powerSet, choice} ∪ separationScheme ∪ replacementScheme

/-- ZFC without power set, in the Gitman–Hamkins–Johnstone form (collection, well-ordering). -/
def ZFCminus : Lset.Theory := baseAxioms ∪ {wellOrdering} ∪ separationScheme ∪ collectionScheme

/-- ZFC with the power set axiom simply deleted (replacement, choice-set AC). -/
def ZFCminusRepl : Lset.Theory := baseAxioms ∪ {choice} ∪ separationScheme ∪ replacementScheme

end SetLang
