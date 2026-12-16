import Extenders
import Mathlib.Tactic.FinCases

/-!
# Part 3, step C: Jensen's hierarchy `J_α[A]` (rudimentary closure)

* The Gödel operations `G₁ … G₁₀` (Jech, *Set Theory*, (13.1)), with Kuratowski pairs and triples
  `(u, v, w) = ((u, v), w)`, plus `G₁₁(X) = X ∩ A` for a predicate `A` (for `J_α[E]` in premice).
* `rudCl A X` : the closure of `X` under these operations (`⋃ₙ stepⁿ X`). The rudimentary functions are exactly the
  compositions of the Gödel operations, so for the `J`-hierarchy this is `rud_A(X)`.
* `JA A α = ⋃_{β < α} rud_A(J_β[A] ∪ {J_β[A]})` : `J_0 = ∅`, `J_{β+1} = rud_A(J_β ∪ {J_β})`, unions at limits.

Sanity checks: `X ⊆ rudCl A X`; the closure contains `{x, y}` and `x ∩ A` for `x, y ∈ X`; `J_β[A] ∈ J_{β+1}[A]`;
the levels increase. (Transitivity of the levels and `J_α = L_α` for `ω·α = α` are the next checks to prove.)
-/

namespace SetLang

universe u

/-- the field `⋃⋃X` of a set of pairs -/
noncomputable def fld (X : ZFSet.{u}) : ZFSet.{u} := ZFSet.sUnion (ZFSet.sUnion X)

/-- ordered triple `((u, v), w)` -/
noncomputable def triple (a b c : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (ZFSet.pair a b) c

/-- a set large enough to contain all components of the triples in `X` -/
noncomputable def tfld (X : ZFSet.{u}) : ZFSet.{u} := fld X ∪ fld (fld X)

/-- The Gödel operations `G₁ … G₁₀` and the predicate operation `G₁₁`, indexed by `Fin 11`. -/
noncomputable def godelOp (A : ZFSet.{u}) : Fin 11 → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}
  | 0, X, Y => {X, Y}
  | 1, X, Y => ZFSet.prod X Y
  | 2, X, Y => ZFSet.sep (fun p => ∃ a ∈ X, ∃ b ∈ Y, a ∈ b ∧ p = ZFSet.pair a b) (ZFSet.prod X Y)
  | 3, X, Y => X \ Y
  | 4, X, Y => X ∩ Y
  | 5, X, _ => ZFSet.sUnion X
  | 6, X, _ => ZFSet.sep (fun a => ∃ b, ZFSet.pair a b ∈ X) (fld X)
  | 7, X, _ => ZFSet.sep (fun p => ∃ a b, p = ZFSet.pair a b ∧ ZFSet.pair b a ∈ X) (ZFSet.prod (fld X) (fld X))
  | 8, X, _ => ZFSet.sep (fun p => ∃ a b c, p = triple a b c ∧ triple a c b ∈ X)
      (ZFSet.prod (ZFSet.prod (tfld X) (tfld X)) (tfld X))
  | 9, X, _ => ZFSet.sep (fun p => ∃ a b c, p = triple a b c ∧ triple b c a ∈ X)
      (ZFSet.prod (ZFSet.prod (tfld X) (tfld X)) (tfld X))
  | 10, X, _ => X ∩ A

/-- `{g x y | x, y ∈ X}` -/
noncomputable def apply2 (g : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sUnion (img (fun x => img (fun y => g x y) X) X)

/-- one closure step: add all values of the operations on elements of `X` -/
noncomputable def rudStep (A X : ZFSet.{u}) : ZFSet.{u} :=
  X ∪ ZFSet.iUnion (fun i : Fin 11 => apply2 (godelOp A i) X)

/-- `n` closure steps -/
noncomputable def rudIter (A X : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => X
  | n + 1 => rudStep A (rudIter A X n)

/-- The rudimentary closure `rud_A(X)`. -/
noncomputable def rudCl (A X : ZFSet.{u}) : ZFSet.{u} := ZFSet.iUnion (fun n : ℕ => rudIter A X n)

/-- Jensen's hierarchy `J_α[A]`. -/
noncomputable def JA (A : ZFSet.{u}) (o : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun a : Set.Iio o => rudCl A (insert (JA A a) (JA A a))
termination_by o
decreasing_by exact a.2

/-! ### Sanity checks -/

lemma mem_apply2 {g : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {X z : ZFSet.{u}} :
    z ∈ apply2 g X ↔ ∃ x ∈ X, ∃ y ∈ X, g x y = z := by
  unfold apply2
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨w, hw, hz⟩
    obtain ⟨x, hx, rfl⟩ := mem_img.1 hw
    obtain ⟨y, hy, rfl⟩ := mem_img.1 hz
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, mem_img.2 ⟨x, hx, rfl⟩, mem_img.2 ⟨y, hy, rfl⟩⟩

lemma subset_rudStep (A X : ZFSet.{u}) : X ⊆ rudStep A X := fun z hz => ZFSet.mem_union.2 (Or.inl hz)

lemma op_mem_rudStep (A X : ZFSet.{u}) (i : Fin 11) {x y : ZFSet.{u}} (hx : x ∈ X) (hy : y ∈ X) :
    godelOp A i x y ∈ rudStep A X :=
  ZFSet.mem_union.2 (Or.inr (ZFSet.mem_iUnion.2 ⟨i, mem_apply2.2 ⟨x, hx, y, hy, rfl⟩⟩))

lemma mem_rudCl {A X z : ZFSet.{u}} : z ∈ rudCl A X ↔ ∃ n, z ∈ rudIter A X n := by
  unfold rudCl; rw [ZFSet.mem_iUnion]

theorem subset_rudCl (A X : ZFSet.{u}) : X ⊆ rudCl A X := fun z hz => mem_rudCl.2 ⟨0, hz⟩

lemma rudIter_mono (A X : ZFSet.{u}) {m n : ℕ} (h : m ≤ n) : rudIter A X m ⊆ rudIter A X n := by
  induction h with
  | refl => exact fun _ hz => hz
  | step _ ih => exact fun z hz => subset_rudStep _ _ (ih hz)

/-- The closure is closed under every operation. -/
theorem op_mem_rudCl (A X : ZFSet.{u}) (i : Fin 11) {x y : ZFSet.{u}} (hx : x ∈ rudCl A X)
    (hy : y ∈ rudCl A X) : godelOp A i x y ∈ rudCl A X := by
  obtain ⟨m, hm⟩ := mem_rudCl.1 hx
  obtain ⟨n, hn⟩ := mem_rudCl.1 hy
  exact mem_rudCl.2 ⟨max m n + 1, op_mem_rudStep A _ i (rudIter_mono A X (le_max_left m n) hm)
    (rudIter_mono A X (le_max_right m n) hn)⟩

/-- pairs `{x, y}` of members lie in the closure -/
example (A X : ZFSet.{u}) {x y : ZFSet.{u}} (hx : x ∈ X) (hy : y ∈ X) : ({x, y} : ZFSet.{u}) ∈ rudCl A X :=
  op_mem_rudCl A X 0 (subset_rudCl A X hx) (subset_rudCl A X hy)

/-- the predicate is available: `x ∩ A` lies in the closure -/
example (A X : ZFSet.{u}) {x : ZFSet.{u}} (hx : x ∈ X) : x ∩ A ∈ rudCl A X :=
  op_mem_rudCl A X 10 (subset_rudCl A X hx) (subset_rudCl A X hx)

lemma mem_JA {A x : ZFSet.{u}} {o : Ordinal.{u}} :
    x ∈ JA A o ↔ ∃ a < o, x ∈ rudCl A (insert (JA A a) (JA A a)) := by
  rw [JA, ZFSet.mem_iUnion]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩; exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, h⟩

/-- `J_β[A] ∈ J_{β+1}[A]`. -/
theorem JA_mem_JA_succ (A : ZFSet.{u}) (b : Ordinal.{u}) : JA A b ∈ JA A (Order.succ b) :=
  mem_JA.2 ⟨b, Order.lt_succ b, subset_rudCl A _ (ZFSet.mem_insert _ _)⟩

/-- The levels increase. -/
theorem JA_mono (A : ZFSet.{u}) {a b : Ordinal.{u}} (h : a ≤ b) : JA A a ⊆ JA A b := by
  intro x hx
  obtain ⟨c, hc, hx⟩ := mem_JA.1 hx
  exact mem_JA.2 ⟨c, lt_of_lt_of_le hc h, hx⟩


/-! ### Transitivity of the rudimentary closure and of the levels `J_α[A]` -/

/-- `z` and everything hereditarily in `z` lies in `T`. -/
def HerIn (T z : ZFSet.{u}) : Prop := z ∈ T ∧ ∀ w, Relation.TransGen (· ∈ ·) w z → w ∈ T

lemma HerIn.mem {T z w : ZFSet.{u}} (h : HerIn T z) (hw : w ∈ z) : HerIn T w :=
  ⟨h.2 w (Relation.TransGen.single hw), fun v hv => h.2 v (hv.tail hw)⟩

lemma herIn_of_trans {T z : ZFSet.{u}} (hz : z ∈ T) (hT : T.IsTransitive) : HerIn T z := by
  refine ⟨hz, fun w hw => ?_⟩
  induction hw with
  | single h => exact hT.subset_of_mem hz h
  | tail _ h ih => exact ih (hT.subset_of_mem hz h)

/-- Build `HerIn` for a set all of whose members are hereditarily in `T`. -/
lemma herIn_of_forall {T z : ZFSet.{u}} (hz : z ∈ T) (h : ∀ w ∈ z, HerIn T w) : HerIn T z := by
  refine ⟨hz, fun w hw => ?_⟩
  obtain ⟨v, hwv, hvz⟩ := Relation.TransGen.tail'_iff.1 hw
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 hwv with rfl | h'
  · exact (h _ hvz).1
  · exact (h v hvz).2 w h'

section Closure
variable (A X : ZFSet.{u})

/-- the closure is closed under `{·, ·}` -/
lemma pair2_mem {a b : ZFSet.{u}} (ha : a ∈ rudCl A X) (hb : b ∈ rudCl A X) :
    ({a, b} : ZFSet.{u}) ∈ rudCl A X := op_mem_rudCl A X 0 ha hb

lemma herIn_pair2 {a b : ZFSet.{u}} (ha : HerIn (rudCl A X) a) (hb : HerIn (rudCl A X) b) :
    HerIn (rudCl A X) {a, b} :=
  herIn_of_forall (pair2_mem A X ha.1 hb.1) fun w hw => by
    rcases ZFSet.mem_pair.1 hw with rfl | rfl
    exacts [ha, hb]

lemma herIn_kpair {a b : ZFSet.{u}} (ha : HerIn (rudCl A X) a) (hb : HerIn (rudCl A X) b) :
    HerIn (rudCl A X) (ZFSet.pair a b) := by
  unfold ZFSet.pair
  exact herIn_pair2 A X (by simpa using herIn_pair2 A X ha ha) (herIn_pair2 A X ha hb)

lemma herIn_triple {a b c : ZFSet.{u}} (ha : HerIn (rudCl A X) a) (hb : HerIn (rudCl A X) b)
    (hc : HerIn (rudCl A X) c) : HerIn (rudCl A X) (triple a b c) :=
  herIn_kpair A X (herIn_kpair A X ha hb) hc

/-- members of `ZFSet.pair a b` give hereditary access to `a` and `b` -/
lemma herIn_of_pair_left {T a b : ZFSet.{u}} (h : HerIn T (ZFSet.pair a b)) : HerIn T a := by
  have h1 : HerIn T {a} := h.mem (by unfold ZFSet.pair; exact ZFSet.mem_pair.2 (Or.inl rfl))
  exact h1.mem (ZFSet.mem_singleton.2 rfl)

lemma herIn_of_pair_right {T a b : ZFSet.{u}} (h : HerIn T (ZFSet.pair a b)) : HerIn T b := by
  have h1 : HerIn T {a, b} := h.mem (by unfold ZFSet.pair; exact ZFSet.mem_pair.2 (Or.inr rfl))
  exact h1.mem (ZFSet.mem_pair.2 (Or.inr rfl))

/-- Every operation maps hereditarily-closed arguments to a hereditarily-closed value. -/
lemma herIn_op (i : Fin 11) {x y : ZFSet.{u}} (hx : HerIn (rudCl A X) x) (hy : HerIn (rudCl A X) y) :
    HerIn (rudCl A X) (godelOp A i x y) := by
  have hmem := op_mem_rudCl A X i hx.1 hy.1
  refine herIn_of_forall hmem fun w hw => ?_
  match i, hw with
  | 0, hw =>
    rcases ZFSet.mem_pair.1 hw with rfl | rfl
    exacts [hx, hy]
  | 1, hw =>
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.1 hw
    exact herIn_kpair A X (hx.mem ha) (hy.mem hb)
  | 2, hw =>
    simp only [godelOp] at hw
    obtain ⟨-, a, ha, b, hb, -, rfl⟩ := ZFSet.mem_sep.1 hw
    exact herIn_kpair A X (hx.mem ha) (hy.mem hb)
  | 3, hw => exact hx.mem (ZFSet.mem_sdiff.1 hw).1
  | 4, hw => exact hx.mem (ZFSet.mem_inter.1 hw).1
  | 5, hw =>
    obtain ⟨z, hz, hwz⟩ := ZFSet.mem_sUnion.1 hw
    exact (hx.mem hz).mem hwz
  | 6, hw =>
    simp only [godelOp] at hw
    obtain ⟨-, b, hb⟩ := ZFSet.mem_sep.1 hw
    exact herIn_of_pair_left (hx.mem hb)
  | 7, hw =>
    simp only [godelOp] at hw
    obtain ⟨-, a, b, rfl, hab⟩ := ZFSet.mem_sep.1 hw
    have h := hx.mem hab
    exact herIn_kpair A X (herIn_of_pair_right h) (herIn_of_pair_left h)
  | 8, hw =>
    simp only [godelOp] at hw
    obtain ⟨-, a, b, c, rfl, habc⟩ := ZFSet.mem_sep.1 hw
    have h := hx.mem habc
    have h1 := herIn_of_pair_left h
    exact herIn_triple A X (herIn_of_pair_left h1) (herIn_of_pair_right h) (herIn_of_pair_right h1)
  | 9, hw =>
    simp only [godelOp] at hw
    obtain ⟨-, a, b, c, rfl, habc⟩ := ZFSet.mem_sep.1 hw
    have h := hx.mem habc
    have h1 := herIn_of_pair_left h
    exact herIn_triple A X (herIn_of_pair_right h) (herIn_of_pair_left h1) (herIn_of_pair_right h1)
  | 10, hw => exact hx.mem (ZFSet.mem_inter.1 hw).1

/-- The rudimentary closure of a transitive set is transitive. -/
theorem rudCl_transitive (hX : X.IsTransitive) : (rudCl A X).IsTransitive := by
  have key : ∀ n, ∀ z ∈ rudIter A X n, HerIn (rudCl A X) z := by
    intro n
    induction n with
    | zero =>
      intro z hz
      refine ⟨subset_rudCl A X hz, fun w hw => subset_rudCl A X ?_⟩
      exact (herIn_of_trans hz hX).2 w hw
    | succ n ih =>
      intro z hz
      rcases ZFSet.mem_union.1 hz with hz | hz
      · exact ih z hz
      · obtain ⟨i, hi⟩ := ZFSet.mem_iUnion.1 hz
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_apply2.1 hi
        exact herIn_op A X i (ih x hx) (ih y hy)
  intro z hz w hw
  obtain ⟨n, hn⟩ := mem_rudCl.1 hz
  exact ((key n z hn).mem hw).1

end Closure

lemma insert_self_transitive {X : ZFSet.{u}} (hX : X.IsTransitive) : (insert X X).IsTransitive := by
  intro y hy z hz
  rcases ZFSet.mem_insert_iff.1 hy with rfl | hy
  · exact ZFSet.mem_insert_iff.2 (Or.inr hz)
  · exact ZFSet.mem_insert_iff.2 (Or.inr (hX.subset_of_mem hy hz))

/-- Every level `J_α[A]` is transitive. -/
theorem JA_transitive (A : ZFSet.{u}) (o : Ordinal.{u}) : (JA A o).IsTransitive := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    intro y hy z hz
    obtain ⟨a, ha, hy⟩ := mem_JA.1 hy
    exact mem_JA.2 ⟨a, ha, rudCl_transitive A _ (insert_self_transitive (ih a ha)) y hy hz⟩

end SetLang
