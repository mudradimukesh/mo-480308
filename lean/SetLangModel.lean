import SetLang
import Mathlib.SetTheory.Cardinal.Order

/-!
# Sanity check for chunk 1: Lean's own model of set theory `ZFSet` satisfies the axioms

If an axiom had been written down wrongly (a wrong variable, a missing negation), it would typically fail in the
intended model. Proving that `ZFSet` satisfies every axiom checks that each sentence says what it should.
-/

namespace SetLang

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

end SetLang
