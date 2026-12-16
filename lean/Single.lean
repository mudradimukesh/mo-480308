import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Semantics
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.VonNeumann
/-!
# $Δ^1_3$ reals in transitive models

Source: https://mathoverflow.net/questions/480308
Credit: @mudradimukesh

This file states Part 2 of the question, the part expressible with the definitions below. Every notion is built
from Mathlib: first-order ZFC (`ZFC`), transitive models, second-order arithmetic and lightface Δ¹ₙ definability
in a class (`IsDeltaIn`), the constructible hierarchy `L_α[A]` (`LA`), sharps computed inside a transitive class
(`sharpIn`, `SharpExistsIn`), Woodin cardinals and Δ¹₂ determinacy (for the other parts), and Turing
reducibility. Sanity lemmas check the definitions in Lean's universe of sets (`ZFSet` satisfies ZFC; `isNat`
defines `ω`; the numerals are the finite ordinals; the levels `L_α[A]` are transitive; …).
-/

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

namespace OMA.S_mo_480308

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

end OMA.S_mo_480308

/-!
# Sanity check for chunk 1: Lean's own model of set theory `ZFSet` satisfies the axioms

If an axiom had been written down wrongly (a wrong variable, a missing negation), it would typically fail in the
intended model. Proving that `ZFSet` satisfies every axiom checks that each sentence says what it should.
-/

namespace OMA.S_mo_480308

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

instance zfsetStr : Lset.Structure ZFSet.{u} where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {n} r xs => match n, r with
    | 2, Rel.mem => xs 0 ∈ xs 1

@[simp] lemma relMap_mem (xs : Fin 2 → ZFSet.{u}) : RelMap (L := Lset) memSym xs ↔ xs 0 ∈ xs 1 := Iff.rfl

variable {n : ℕ} {v : Empty → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}

@[simp] lemma realize_x (i : Fin n) : (x i).realize (Sum.elim v xs) = xs i := rfl

@[simp] lemma realize_mem (s t : T n) :
    (mem s t).Realize v xs ↔ s.realize (Sum.elim v xs) ∈ t.realize (Sum.elim v xs) := by
  unfold mem
  rw [BoundedFormula.realize_rel₂, relMap_mem]
  rfl

@[simp] lemma realize_top {xs : Fin (n + 1) → ZFSet.{u}} : (top n).realize (Sum.elim v xs) = xs (Fin.last n) := rfl

@[simp] lemma realize_up (t : T n) {xs : Fin (n + 1) → ZFSet.{u}} :
    (up t).realize (Sum.elim v xs) = t.realize (Sum.elim v (xs ∘ Fin.castSucc)) := by
  unfold up
  rw [Term.realize_relabel]
  congr 1
  funext a
  rcases a with a | a
  · exact a.elim
  · rfl

theorem sat_extensionality : ZFSet.{u} ⊨ extensionality := by
  simp only [extensionality, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_mem, realize_x,
    BoundedFormula.realize_bdEqual]
  intro a b h
  apply ZFSet.ext
  intro z
  simpa [Fin.snoc] using h z


theorem sat_foundation : ZFSet.{u} ⊨ foundation := by
  simp only [foundation, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_mem, realize_x]
  simp only [Fin.snoc]
  simp
  intro a z hz
  have hne : a ≠ ∅ := fun h => by rw [h] at hz; exact ZFSet.notMem_empty z hz
  obtain ⟨y, hy, hdis⟩ := ZFSet.regularity a hne
  refine ⟨y, hy, fun w hw hwa => ?_⟩
  have : w ∈ a ∩ y := ZFSet.mem_inter.2 ⟨hwa, hw⟩
  rw [hdis] at this
  exact ZFSet.notMem_empty w this

theorem sat_pairing : ZFSet.{u} ⊨ pairing := by
  simp only [pairing, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_mem, realize_x]
  simp only [Fin.snoc]
  simp
  intro a b
  exact ⟨{a, b}, ZFSet.mem_pair.2 (Or.inl rfl), ZFSet.mem_pair.2 (Or.inr rfl)⟩

theorem sat_union : ZFSet.{u} ⊨ union := by
  simp only [union, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    realize_mem, realize_x]
  simp only [Fin.snoc]
  simp
  intro a
  exact ⟨ZFSet.sUnion a, fun y z hz hy => ZFSet.mem_sUnion_of_mem hz hy⟩

theorem sat_powerSet : ZFSet.{u} ⊨ powerSet := by
  simp only [powerSet, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, realize_mem, realize_x]
  simp only [Fin.snoc]
  simp
  intro a
  exact ⟨ZFSet.powerset a, fun y hy => ZFSet.mem_powerset.2 fun z hz => hy z hz⟩

theorem sat_infinity : ZFSet.{u} ⊨ infinity := by
  simp only [infinity, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, realize_mem, realize_x]
  simp only [Fin.snoc]
  simp
  refine ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, fun z => ZFSet.notMem_empty z⟩, fun y hy => ?_⟩
  refine ⟨insert y y, ZFSet.omega_succ hy, fun z => ?_⟩
  rw [ZFSet.mem_insert_iff]
  tauto


/-! ### Schemes -/

section Schemes
variable {k : ℕ}

lemma snoc_val {m : ℕ} (p : Fin m → ZFSet.{u}) (a : ZFSet.{u}) (i : Fin (m + 1)) :
    (Fin.snoc p a : Fin (m + 1) → ZFSet.{u}) i = if h : i.val < m then p ⟨i.val, h⟩ else a := by
  simp only [Fin.snoc, Fin.castLT, cast_eq]

lemma snoc3 (ws : Fin k → ZFSet.{u}) (a b c : ZFSet.{u}) (i : ℕ) (hi : i < k + 3) :
    (Fin.snoc (Fin.snoc (Fin.snoc ws a) b) c : Fin (k + 3) → ZFSet.{u}) ⟨i, hi⟩ =
      if h : i < k then ws ⟨i, h⟩ else if i = k then a else if i = k + 1 then b else c := by
  simp only [snoc_val]
  split_ifs <;> first | rfl | omega

lemma snoc2 (ws : Fin k → ZFSet.{u}) (a b : ZFSet.{u}) (i : ℕ) (hi : i < k + 2) :
    (Fin.snoc (Fin.snoc ws a) b : Fin (k + 2) → ZFSet.{u}) ⟨i, hi⟩ =
      if h : i < k then ws ⟨i, h⟩ else if i = k then a else b := by
  simp only [snoc_val]
  split_ifs <;> first | rfl | omega

lemma snoc4 (ws : Fin k → ZFSet.{u}) (a b c d : ZFSet.{u}) (i : ℕ) (hi : i < k + 4) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ws a) b) c) d : Fin (k + 4) → ZFSet.{u}) ⟨i, hi⟩ =
      if h : i < k then ws ⟨i, h⟩ else if i = k then a else if i = k + 1 then b else
        if i = k + 2 then c else d := by
  simp only [snoc_val]
  split_ifs <;> first | rfl | omega

/-- separation: the lifted formula sees `(w, x, z)` -/
lemma lift_sep (φ : F (k + 2)) (ws : Fin k → ZFSet.{u}) (a b c : ZFSet.{u}) :
    (φ.liftAt 1 (k + 1)).Realize v (Fin.snoc (Fin.snoc (Fin.snoc ws a) b) c) ↔
      φ.Realize v (Fin.snoc (Fin.snoc ws a) c) := by
  rw [BoundedFormula.realize_liftAt_one (by omega)]
  apply iff_of_eq; congr 1; funext ⟨i, hi⟩
  simp only [Function.comp_apply]
  split_ifs with h
  · simp only [Fin.castSucc_mk] ; rw [snoc3, snoc2]; split_ifs <;> first | rfl | omega
  · simp only [Fin.succ_mk]; rw [snoc3, snoc2]; split_ifs <;> first | rfl | omega

/-- collection/replacement antecedent: the formula sees `(w, u, v)` at levels `(k+1, k+2)` -/
lemma lift1 (φ : F (k + 2)) (ws : Fin k → ZFSet.{u}) (a b c : ZFSet.{u}) :
    (φ.liftAt 1 k).Realize v (Fin.snoc (Fin.snoc (Fin.snoc ws a) b) c) ↔
      φ.Realize v (Fin.snoc (Fin.snoc ws b) c) := by
  rw [BoundedFormula.realize_liftAt_one (by omega)]
  apply iff_of_eq; congr 1; funext ⟨i, hi⟩
  simp only [Function.comp_apply]
  split_ifs with h
  · simp only [Fin.castSucc_mk] ; rw [snoc3, snoc2]; split_ifs <;> first | rfl | omega
  · simp only [Fin.succ_mk]; rw [snoc3, snoc2]; split_ifs <;> first | rfl | omega

/-- collection/replacement consequent: the formula sees `(w, u, v)` at levels `(k+2, k+3)` -/
lemma lift2 (φ : F (k + 2)) (ws : Fin k → ZFSet.{u}) (a b c d : ZFSet.{u}) :
    (φ.liftAt 2 k).Realize v (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ws a) b) c) d) ↔
      φ.Realize v (Fin.snoc (Fin.snoc ws c) d) := by
  rw [BoundedFormula.realize_liftAt (by omega)]
  apply iff_of_eq; congr 1; funext ⟨i, hi⟩
  simp only [Function.comp_apply]
  split_ifs with h
  · simp only [Fin.castAdd_mk]; rw [snoc4, snoc2]; split_ifs <;> first | rfl | omega
  · simp only [Fin.addNat_mk]; rw [snoc4, snoc2]; split_ifs <;> first | rfl | omega

/-- replacement uniqueness clause: the formula sees `(w, u, v')` at levels `(k+1, k+3)` -/
lemma lift11 (φ : F (k + 2)) (ws : Fin k → ZFSet.{u}) (a b c d : ZFSet.{u}) :
    ((φ.liftAt 1 k).liftAt 1 (k + 2)).Realize v (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ws a) b) c) d) ↔
      φ.Realize v (Fin.snoc (Fin.snoc ws b) d) := by
  rw [BoundedFormula.realize_liftAt_one (by omega), BoundedFormula.realize_liftAt_one (by omega)]
  apply iff_of_eq; congr 1; funext ⟨i, hi⟩
  simp only [Function.comp_apply]
  split_ifs with h1 h2 h2 <;>
    simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.coe_castSucc, Fin.val_succ] at * <;>
    (rw [snoc4, snoc2]; split_ifs <;> first | rfl | omega)

theorem sat_separation (φ : F (k + 2)) : ZFSet.{u} ⊨ separation φ := by
  simp only [separation, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_mem, realize_x, lift_sep]
  intro ws a
  refine ⟨ZFSet.sep (fun z => φ.Realize default (Fin.snoc (Fin.snoc ws a) z)) a, fun z => ?_⟩
  rw [snoc3, snoc3, snoc3]
  simp only [lt_irrefl, dite_false, show ¬ (k + 2 < k) by omega, show ¬ (k + 1 < k) by omega,
    show ¬ (k + 2 = k) by omega, show ¬ (k + 2 = k + 1) by omega, show ¬ (k + 1 = k) by omega,
    if_true, if_false, ZFSet.mem_sep]
  congr! 3

/-- choose a witness when one exists -/
noncomputable def pick (P : ZFSet.{u} → Prop) : ZFSet.{u} :=
  by classical exact if h : ∃ y, P y then Classical.choose h else ∅

lemma pick_spec {P : ZFSet.{u} → Prop} (h : ∃ y, P y) : P (pick P) := by
  unfold pick; rw [dif_pos h]; exact Classical.choose_spec h

/-- the image of `x` under any function (all functions are classically definable) -/
noncomputable def img (f : ZFSet.{u} → ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  @ZFSet.image f (Classical.allZFSetDefinable _) x

lemma mem_img {f : ZFSet.{u} → ZFSet.{u}} {x y : ZFSet.{u}} : y ∈ img f x ↔ ∃ z ∈ x, f z = y :=
  @ZFSet.mem_image f (Classical.allZFSetDefinable _) x y

theorem sat_collection (φ : F (k + 2)) : ZFSet.{u} ⊨ collection φ := by
  simp only [collection, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_mem, realize_x, lift1, lift2]
  intro ws a h
  simp only [snoc2, snoc3, show ¬ (k + 1 < k) by omega, show ¬ (k + 1 = k) by omega,
    show ¬ (k + 2 < k) by omega, show ¬ (k + 2 = k) by omega, show ¬ (k + 2 = k + 1) by omega,
    lt_irrefl, dite_false, if_true, if_false] at h
  choose! f hf using h
  refine ⟨img f a, fun u hu => ?_⟩
  rw [snoc3, snoc3] at hu
  simp only [show ¬ (k + 2 < k) by omega, show ¬ (k + 2 = k) by omega, show ¬ (k + 2 = k + 1) by omega,
    lt_irrefl, dite_false, if_true, if_false] at hu
  refine ⟨f u, ?_, hf u hu⟩
  rw [snoc4, snoc4]
  simp only [show ¬ (k + 3 < k) by omega, show ¬ (k + 3 = k) by omega, show ¬ (k + 3 = k + 1) by omega,
    show ¬ (k + 3 = k + 2) by omega, show ¬ (k + 1 < k) by omega, show ¬ (k + 1 = k) by omega,
    dite_false, if_true, if_false]
  exact mem_img.2 ⟨u, hu, rfl⟩

theorem sat_replacement (φ : F (k + 2)) : ZFSet.{u} ⊨ replacement φ := by
  simp only [replacement, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_mem, realize_x, lift1, lift2, lift11]
  intro ws a h
  simp only [snoc2, snoc3, show ¬ (k + 1 < k) by omega, show ¬ (k + 1 = k) by omega,
    show ¬ (k + 2 < k) by omega, show ¬ (k + 2 = k) by omega, show ¬ (k + 2 = k + 1) by omega,
    lt_irrefl, dite_false, if_true, if_false] at h
  choose! f hf using h
  refine ⟨img f a, fun u hu => ?_⟩
  rw [snoc3, snoc3] at hu
  simp only [show ¬ (k + 2 < k) by omega, show ¬ (k + 2 = k) by omega, show ¬ (k + 2 = k + 1) by omega,
    lt_irrefl, dite_false, if_true, if_false] at hu
  refine ⟨f u, ?_, (hf u hu).1⟩
  rw [snoc4, snoc4]
  simp only [show ¬ (k + 3 < k) by omega, show ¬ (k + 3 = k) by omega, show ¬ (k + 3 = k + 1) by omega,
    show ¬ (k + 3 = k + 2) by omega, show ¬ (k + 1 < k) by omega, show ¬ (k + 1 = k) by omega,
    dite_false, if_true, if_false]
  exact mem_img.2 ⟨u, hu, rfl⟩

end Schemes


/-! ### Choice and well-ordering -/

theorem sat_choice : ZFSet.{u} ⊨ choice := by
  simp only [choice, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_mem, realize_x]
  simp only [Fin.snoc]
  simp
  intro a hne hdis
  refine ⟨img (fun y => pick (· ∈ y)) a, fun y hy => ?_⟩
  have hp : pick (· ∈ y) ∈ y := pick_spec (hne y hy)
  refine ⟨pick (· ∈ y), ⟨hp, mem_img.2 ⟨y, hy, rfl⟩⟩, fun z hz hzc => ?_⟩
  obtain ⟨y', hy', rfl⟩ := mem_img.1 hzc
  by_contra hne'
  have hyy : y ≠ y' := fun h => hne' (by rw [h])
  exact hdis y hy y' hy' hyy _ hz (pick_spec (hne y' hy'))

section Pairs
variable {n : ℕ} {v : Empty → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}

@[simp] lemma realize_isSing (w a : T n) :
    (isSing w a).Realize v xs ↔ w.realize (Sum.elim v xs) = {a.realize (Sum.elim v xs)} := by
  simp only [isSing, BoundedFormula.realize_all, BoundedFormula.realize_iff, realize_mem, realize_top,
    realize_up, BoundedFormula.realize_bdEqual, Fin.snoc_last, Fin.snoc_comp_castSucc]
  constructor
  · intro h; ext t; rw [ZFSet.mem_singleton]; exact h t
  · intro h t; rw [h, ZFSet.mem_singleton]

@[simp] lemma realize_isDoub (w a b : T n) :
    (isDoub w a b).Realize v xs ↔
      w.realize (Sum.elim v xs) = {a.realize (Sum.elim v xs), b.realize (Sum.elim v xs)} := by
  simp only [isDoub, BoundedFormula.realize_all, BoundedFormula.realize_iff, realize_mem, realize_top,
    realize_up, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Fin.snoc_last,
    Fin.snoc_comp_castSucc]
  constructor
  · intro h; ext t; rw [ZFSet.mem_pair]; exact h t
  · intro h t; rw [h, ZFSet.mem_pair]

@[simp] lemma realize_isPair (p a b : T n) :
    (isPair p a b).Realize v xs ↔
      p.realize (Sum.elim v xs) = ZFSet.pair (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)) := by
  simp only [isPair, BoundedFormula.realize_all, BoundedFormula.realize_iff, realize_mem, realize_top,
    realize_up, BoundedFormula.realize_sup, realize_isSing, realize_isDoub, Fin.snoc_last,
    Fin.snoc_comp_castSucc]
  unfold ZFSet.pair
  constructor
  · intro h; ext t; rw [ZFSet.mem_pair]; exact h t
  · intro h t; rw [h, ZFSet.mem_pair]

@[simp] lemma realize_inRel (r a b : T n) :
    (inRel r a b).Realize v xs ↔
      ZFSet.pair (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)) ∈ r.realize (Sum.elim v xs) := by
  simp only [inRel, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_mem, realize_top,
    realize_up, realize_isPair, Fin.snoc_last, Fin.snoc_comp_castSucc]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact hp
  · intro h; exact ⟨_, h, rfl⟩

end Pairs

theorem sat_wellOrdering : ZFSet.{u} ⊨ wellOrdering := by
  simp only [wellOrdering, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_mem, realize_x, realize_inRel]
  simp only [Fin.snoc]
  simp
  intro a
  let R : ZFSet.{u} → ZFSet.{u} → Prop := WellOrderingRel
  have hmem : ∀ b c, ZFSet.pair b c ∈ ZFSet.pairSep R a a ↔ b ∈ a ∧ c ∈ a ∧ R b c := by
    intro b c
    rw [ZFSet.mem_pairSep]
    constructor
    · rintro ⟨b', hb', c', hc', he, hr⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he
      exact ⟨hb', hc', hr⟩
    · rintro ⟨hb, hc, hr⟩; exact ⟨b, hb, c, hc, rfl, hr⟩
  refine ⟨ZFSet.pairSep R a a, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · intro b _ h
    exact irrefl_of R b ((hmem b b).1 h).2.2
  · intro b hb c _ d hd h1 h2
    exact (hmem b d).2 ⟨hb, hd, trans_of R ((hmem b c).1 h1).2.2 ((hmem c d).1 h2).2.2⟩
  · intro b hb c hc hbc
    rcases trichotomous_of R b c with h | h | h
    · exact Or.inl ((hmem b c).2 ⟨hb, hc, h⟩)
    · exact absurd h hbc
    · exact Or.inr ((hmem c b).2 ⟨hc, hb, h⟩)
  · intro s _ e he
    obtain ⟨m, hm, hmin⟩ := (WellOrderingRel.isWellOrder (α := ZFSet.{u})).wf.has_min
      {z | z ∈ s} ⟨e, he⟩
    exact ⟨m, hm, fun c hc h => hmin c hc ((hmem c m).1 h).2.2⟩

/-! ### The theories -/

theorem sat_base : ZFSet.{u} ⊨ baseAxioms := by
  refine ⟨fun σ hσ => ?_⟩
  simp only [baseAxioms, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl
  exacts [sat_extensionality, sat_foundation, sat_pairing, sat_union, sat_infinity]

/-- Lean's set-theoretic universe `ZFSet` is a model of ZFC. -/
theorem zfset_models_ZFC : ZFSet.{u} ⊨ ZFC := by
  refine ⟨fun σ hσ => ?_⟩
  simp only [ZFC, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, separationScheme,
    replacementScheme, Set.mem_ofPred_eq] at hσ
  rcases hσ with ((h | rfl | rfl) | ⟨k, φ, rfl⟩) | ⟨k, φ, rfl⟩
  · exact sat_base.realize_of_mem σ h
  · exact sat_powerSet
  · exact sat_choice
  · exact sat_separation φ
  · exact sat_replacement φ

/-- `ZFSet` is a model of ZFC without power set (Gitman–Hamkins–Johnstone form). -/
theorem zfset_models_ZFCminus : ZFSet.{u} ⊨ ZFCminus := by
  refine ⟨fun σ hσ => ?_⟩
  simp only [ZFCminus, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, separationScheme,
    collectionScheme, Set.mem_ofPred_eq] at hσ
  rcases hσ with ((h | rfl) | ⟨k, φ, rfl⟩) | ⟨k, φ, rfl⟩
  · exact sat_base.realize_of_mem σ h
  · exact sat_wellOrdering
  · exact sat_separation φ
  · exact sat_collection φ

/-- `ZFSet` is a model of ZFC with the power set axiom deleted. -/
theorem zfset_models_ZFCminusRepl : ZFSet.{u} ⊨ ZFCminusRepl := by
  refine ⟨fun σ hσ => ?_⟩
  simp only [ZFCminusRepl, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, separationScheme,
    replacementScheme, Set.mem_ofPred_eq] at hσ
  rcases hσ with ((h | rfl) | ⟨k, φ, rfl⟩) | ⟨k, φ, rfl⟩
  · exact sat_base.realize_of_mem σ h
  · exact sat_choice
  · exact sat_separation φ
  · exact sat_replacement φ

end OMA.S_mo_480308

/-!
# Chunk 2: set models, class models, transitive models and ω-models

* `Elts W` : the elements of a class `W` (a set of `ZFSet`s), as an `Lset`-structure with the true `∈`.
  A set `M` is the class `↑M := {z | z ∈ M}`; inner models are classes.
* `IsTransitiveModel T M` : `M` is a transitive set and `(M, ∈) ⊨ T`.
* `IsOmegaModel T N` : an arbitrary structure `(N, E)` with `N ⊨ T` whose natural numbers are all standard,
  i.e. every `a` with `N ⊨ isNat[a]` is the `n`-th von Neumann numeral of `N` for some actual `n : ℕ`.
* `num n` : the von Neumann numeral `n` as a `ZFSet` (the ordinal `n`), and `omegaSet` the ordinal `ω`.
-/

namespace OMA.S_mo_480308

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

end OMA.S_mo_480308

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

namespace OMA.S_mo_480308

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

end OMA.S_mo_480308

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

namespace OMA.S_mo_480308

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

end OMA.S_mo_480308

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

namespace OMA.S_mo_480308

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

end OMA.S_mo_480308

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

namespace OMA.S_mo_480308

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

end OMA.S_mo_480308

/-!
# Chunk 8: the questions as Lean statements (what can be stated with chunks 1–6)

**Part 2** is fully expressible with the definitions built so far, and is stated below twice: the base question and
the stronger variant in the parenthesis.

**Part 1** asks for the consistency strength of a first-order theory. Stating it needs the sentence "some real is
not Δ¹₃ in any transitive model of ZFC\P" as a sentence of `Lset` (satisfaction for set models coded inside set
theory), and "ZFC + there is a Woodin cardinal" as an `Lset`-theory. Not yet available (see NOTES.md).

**Part 3** needs the inner model `M₁` and the sharp `M₁#` (fine structure and iterability). Not yet available.
-/

namespace OMA.S_mo_480308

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

end OMA.S_mo_480308
namespace OMA.S_mo_480308

/-- Part 2 of MathOverflow 480308: if every real has a sharp, is every real `r` with `0# ∉ L[r]` Δ¹₃ in some
transitive model of `ZFC + V = L[0#]` (with `0#` as computed in that model)? -/
theorem main : Part2.{0} := by
  sorry

end OMA.S_mo_480308
