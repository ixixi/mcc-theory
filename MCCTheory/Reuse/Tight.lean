module

public import MCCTheory.Reuse.Greedy
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
An exact rational instance for Theorem 6.1. Each task can be won by its
entire core subset or by one designated decoy. The decoys come in layers,
each receiving the same fraction of the mass left by the earlier layers.
-/

@[expose] public section
namespace MCCTheory.Reuse

open Finset

/-- The `k` core names and `k / b` layers of `b` decoy names. -/
abbrev TightName (k b : ℕ) := Fin k ⊕ (Fin (k / b) × Fin b)

namespace Tight

section Binary

variable {α : Type*} [DecidableEq α]

private def gain (i : Finset α × Option α) (S : Finset α) : ℚ :=
  if i.1 ⊆ S ∨ i.2 ∈ S.image some then 1 else 0

private theorem binary (i : Finset α × Option α) (S : Finset α) :
    gain i S = 0 ∨ gain i S = 1 := by
  unfold gain
  split <;> simp

private theorem mono (i : Finset α × Option α) : Monotone (gain i) := by
  intro S T h
  unfold gain
  split
  · next hv =>
      have h' : i.1 ⊆ T ∨ i.2 ∈ T.image some := by
        rcases hv with hc | ha
        · exact Or.inl (hc.trans h)
        · exact Or.inr (image_subset_image h ha)
      rw [ite_eq_left h']
  · split <;> simp

private theorem normalized (i : Finset α × Option α) (h : 0 < i.1.card) :
    gain i ∅ = 0 := by
  simp [gain, Finset.card_pos.mp h |>.ne_empty]

private theorem rank_le {r : ℕ} (hr : 1 ≤ r) {i : Finset α × Option α}
    (hi : i.1.card = r) {t : ℚ} (ht : 0 < t) {W : Finset α}
    (hW : Witness (gain i) t W) : W.card ≤ r := by
  have hit : i.1 ⊆ W ∨ i.2 ∈ W.image some := by
    by_contra hn
    have h0 : gain i W = 0 := by unfold gain; rw [ite_eq_right hn]
    exact (not_le.mpr ht) (hW.1.trans_eq h0)
  have hmin (V : Finset α) (hv : V ⊆ W) (hwin : i.1 ⊆ V ∨ i.2 ∈ V.image some) :
      W ⊆ V := by
    by_contra hn
    have heq : gain i W = gain i V := by unfold gain; rw [ite_eq_left hit, ite_eq_left hwin]
    exact (not_le.mpr (hW.2 V ⟨hv, hn⟩)) (hW.1.trans_eq heq)
  rcases hit with hc | hd
  · exact (card_le_card (hmin _ hc (.inl (Finset.Subset.refl _)))).trans_eq hi
  · obtain ⟨a, ha, heq⟩ := mem_image.mp hd
    have hsub := hmin {a} (singleton_subset_iff.mpr ha)
      (.inr (mem_image.mpr ⟨a, mem_singleton_self _, heq⟩))
    exact (card_le_card hsub).trans ((card_singleton a).le.trans hr)

private theorem rank_attained (C : Finset α) (a : α) (ha : a ∉ C) :
    Witness (gain (C, some a)) 1 C := by
  refine ⟨by simp [gain], ?_⟩
  intro V hV
  have hna : a ∉ V := fun h => ha (hV.1 h)
  simp [gain, hV.2, hna]

variable [Fintype α]

private def labels (α : Type*) [Fintype α] [DecidableEq α] : Finset (Option α) :=
  insert none (univ.image some)

private def tasks (core : Finset α) (r : ℕ) :=
  core.powersetCard r ×ˢ labels α

private def wt (u : α → ℚ) (z : ℚ) (i : Finset α × Option α) : ℚ := i.2.elim z u

private theorem score_one (u : α → ℚ) (z : ℚ) (hsum : z + ∑ a, u a = 1)
    (C S : Finset α) :
    (∑ a ∈ labels α, wt u z (C, a) * gain (C, a) S) =
      (∑ a ∈ S, u a) + if C ⊆ S then 1 - ∑ a ∈ S, u a else 0 := by
  unfold labels
  rw [sum_insert (by simp), sum_image (show Function.Injective (@some α) from
    fun _ _ h => Option.some.inj h).injOn]
  by_cases hC : C ⊆ S
  · simp [wt, gain, hC, hsum]
  · simp [wt, gain, hC]

private theorem score_formula (u : α → ℚ) (z : ℚ) (hsum : z + ∑ a, u a = 1)
    (core S : Finset α) (r : ℕ) :
    weightedGain (tasks core r) (wt u z) gain S =
      (core.card.choose r : ℚ) * (∑ a ∈ S, u a) +
        ((S ∩ core).card.choose r : ℚ) * (1 - ∑ a ∈ S, u a) := by
  have hfil : (core.powersetCard r).filter (· ⊆ S) = (S ∩ core).powersetCard r := by
    ext C
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨subset_inter h.2 h.1.1, h.1.2⟩,
      fun h => ⟨⟨h.1.trans inter_subset_right, h.2⟩, h.1.trans inter_subset_left⟩⟩
  unfold weightedGain tasks
  rw [sum_product]
  simp_rw [score_one u z hsum]
  rw [sum_add_distrib, ← sum_filter, hfil]
  simp [nsmul_eq_mul, card_powersetCard, mul_sub]

end Binary

section Layers

variable {k b : ℕ}

private def tier : TightName k b → ℕ
  | .inl _ => k / b
  | .inr x => x.1.val

private def cores (k b : ℕ) : Finset (TightName k b) := univ.filter (tier · = k / b)

private def layer (k b m : ℕ) : Finset (TightName k b) := univ.filter (tier · = m)

private def prior (k b m : ℕ) : Finset (TightName k b) := univ.filter (tier · < m)

private theorem cores_card (k b : ℕ) : (cores k b).card = k := by
  have heq : cores k b = (univ : Finset (Fin k)).image Sum.inl := by
    ext a
    simp only [cores, mem_filter, mem_univ, true_and]
    cases a with
    | inl i => simp [tier]
    | inr x => simp [tier, ne_of_lt x.1.isLt]
  rw [heq, card_image_of_injective _ (fun _ _ h => Sum.inl.inj h), card_fin]

private theorem layer_card {m : ℕ} (hm : m < k / b) : (layer k b m).card = b := by
  let pick : Fin b → TightName k b := fun i => .inr (⟨m, hm⟩, i)
  have hinj : Function.Injective pick := fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)
  have heq : layer k b m = univ.image pick := by
    ext a
    simp only [layer, mem_filter, mem_univ, true_and]
    cases a with
    | inl i => simp [tier, pick, ne_of_gt hm]
    | inr x =>
      simp [tier, pick]
      constructor
      · intro h
        exact ⟨x.2, Prod.ext (Fin.ext h.symm) rfl⟩
      · rintro ⟨a, rfl⟩
        rfl
  rw [heq, card_image_of_injective _ hinj, card_fin]

private theorem prior_zero (k b : ℕ) : prior k b 0 = ∅ := by
  simp [prior]

private theorem prior_succ (k b m : ℕ) :
    prior k b (m + 1) = prior k b m ∪ layer k b m := by
  ext a
  simp [prior, layer, Nat.lt_succ_iff, le_iff_lt_or_eq]

private theorem prior_disjoint (k b m : ℕ) : Disjoint (prior k b m) (layer k b m) := by
  rw [disjoint_iff_inter_eq_empty]
  ext a
  simp [prior, layer]
  omega

private theorem prior_cores {m : ℕ} (hm : m ≤ k / b) : prior k b m ∩ cores k b = ∅ := by
  ext a
  simp [prior, cores]
  omega

private theorem prior_card {m : ℕ} (hm : m ≤ k / b) : (prior k b m).card = m * b := by
  induction m with
  | zero => simp [prior_zero]
  | succ m ih =>
      rw [prior_succ, card_union_of_disjoint (prior_disjoint ..),
        ih (Nat.le_of_succ_le hm), layer_card hm, Nat.succ_mul]

private def rate (p : ℚ) (b m : ℕ) := p / b * (1 - p) ^ m

private def value (p : ℚ) (a : TightName k b) : ℚ :=
  if tier a < k / b then rate p b (tier a) else 0

private theorem value_nonneg {p : ℚ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (a : TightName k b) :
    0 ≤ value p a := by
  unfold value
  split
  · exact mul_nonneg (div_nonneg hp (Nat.cast_nonneg _))
      (pow_nonneg (sub_nonneg.mpr hp1) _)
  · exact le_rfl

private theorem rate_mul (p : ℚ) (m : ℕ) (hb : 0 < b) :
    (b : ℚ) * rate p b m = p * (1 - p) ^ m := by
  rw [rate, ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr hb).ne']

private theorem value_prior (p : ℚ) (hb : 0 < b) {m : ℕ} (hm : m ≤ k / b) :
    (∑ a ∈ prior k b m, value p a) = 1 - (1 - p) ^ m := by
  induction m with
  | zero => simp [prior_zero]
  | succ m ih =>
      have hl : (∑ a ∈ layer k b m, value p a) = (b : ℚ) * rate p b m := by
        calc
          _ = ∑ _ ∈ layer k b m, rate p b m := by
            apply sum_congr rfl
            intro a ha
            have ht : tier a = m := (mem_filter.mp ha).2
            rw [value, ht, ite_eq_left (show m < k / b from hm)]
          _ = _ := by rw [sum_const, nsmul_eq_mul, layer_card hm]
      rw [prior_succ, sum_union (prior_disjoint ..), ih (Nat.le_of_succ_le hm), hl,
        rate_mul p m hb, pow_succ]
      ring

private theorem value_total (p : ℚ) (hb : 0 < b) :
    (1 - p) ^ (k / b) + (∑ a : TightName k b, value p a) = 1 := by
  have hsum : (∑ a : TightName k b, value p a) =
      ∑ a ∈ prior k b (k / b), value p a := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro a _ ha
    have ht : ¬tier a < k / b := by simpa [prior] using ha
    rw [value, ite_eq_right ht]
  rw [hsum, value_prior p hb le_rfl, add_sub_cancel]

private theorem value_budget {p : ℚ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ}
    (hb : 0 < b) {A : Finset (TightName k b)} (hd : Disjoint A (prior k b m))
    (hsize : A.card ≤ b) :
    (∑ a ∈ A, value p a) + ((A ∩ cores k b).card : ℚ) * rate p b m ≤
      p * (1 - p) ^ m := by
  have hz : (∑ a ∈ A ∩ cores k b, value p a) = 0 := by
    apply sum_eq_zero
    intro a ha
    have ht : tier a = k / b := (mem_filter.mp (mem_inter.mp ha).2).2
    simp [value, ht]
  have hrate : 0 ≤ rate p b m :=
    mul_nonneg (div_nonneg hp (Nat.cast_nonneg _)) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hc : ∑ a ∈ A \ cores k b, value p a ≤ ((A \ cores k b).card : ℚ) * rate p b m := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro a ha
    have hnot : a ∉ prior k b m :=
      fun h => disjoint_iff_ne.mp hd a (mem_sdiff.mp ha).1 a h rfl
    have ht : m ≤ tier a := le_of_not_gt fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
    unfold value
    split
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (sub_le_self _ hp) ht)
        (div_nonneg hp (Nat.cast_nonneg _))
    · exact hrate
  rw [← sum_inter_add_sum_sdiff A (cores k b), hz, zero_add, ← rate_mul p m hb]
  refine (add_le_add hc le_rfl).trans ?_
  rw [← add_mul, ← Nat.cast_add, Nat.add_comm, card_inter_add_card_sdiff]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) hrate

end Layers

section Fraction

private theorem choose_fraction {j b r : ℕ} (hr : 1 ≤ r) (hj : j ≤ b) :
    j.choose r * b ≤ b.choose r * j := by
  have hid (n : ℕ) : n.choose r * r = n * (n - 1).choose (r - 1) := by
    simpa using (Nat.choose_mul (n := n) hr)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r from hr)
  calc
    _ = j * (j - 1).choose (r - 1) * b := by rw [← hid]; ring
    _ ≤ j * (b - 1).choose (r - 1) * b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.choose_le_choose _ (Nat.sub_le_sub_right hj _)))
    _ = _ := by rw [mul_comm j _, mul_assoc, mul_comm j b, ← mul_assoc,
      mul_comm _ b, ← hid]; ring

private def ratio (k b r : ℕ) : ℚ := (b.choose r : ℚ) / k.choose r

private theorem ratio_nonneg (k b r : ℕ) : 0 ≤ ratio k b r :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem ratio_le {k b : ℕ} (hbk : b ≤ k) (r : ℕ) : ratio k b r ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.choose_le_choose _ hbk)) (Nat.cast_nonneg _)

private theorem core_budget {j k b r : ℕ} (hr : 1 ≤ r) (hrb : r ≤ b)
    (hbk : b ≤ k) (hj : j ≤ b) (m : ℕ) :
    (j.choose r : ℚ) * (1 - ratio k b r) ^ m ≤
      (k.choose r : ℚ) * (j * rate (ratio k b r) b m) := by
  have hb : 0 < b := hr.trans hrb
  have hfrac : (j.choose r : ℚ) * b ≤ (b.choose r : ℚ) * j := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
    exact choose_fraction hr hj
  have hmul : (k.choose r : ℚ) * ratio k b r = b.choose r :=
    mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.choose_pos (hrb.trans hbk))).ne'
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hb)
  calc
    _ = (j.choose r : ℚ) * b * (1 - ratio k b r) ^ m := by ring
    _ ≤ (b.choose r : ℚ) * j * (1 - ratio k b r) ^ m :=
      mul_le_mul_of_nonneg_right hfrac (pow_nonneg (sub_nonneg.mpr (ratio_le hbk r)) _)
    _ = (k.choose r : ℚ) * (j * (ratio k b r * (1 - ratio k b r) ^ m)) := by
      rw [← hmul]
      ring
    _ = _ := by rw [← rate_mul _ m hb]; ring

end Fraction

section Score

variable {k b r : ℕ}

private def raw (k b r : ℕ) (S : Finset (TightName k b)) : ℚ :=
  weightedGain (tasks (cores k b) r)
    (wt (value (ratio k b r)) ((1 - ratio k b r) ^ (k / b))) gain S

private def weight (k b r : ℕ) (i : Finset (TightName k b) × Option (TightName k b)) : ℚ :=
  wt (value (ratio k b r)) ((1 - ratio k b r) ^ (k / b)) i / k.choose r

private def score (k b r : ℕ) :=
  weightedGain (tasks (cores k b) r) (weight k b r) gain

private theorem weight_nonneg (hbk : b ≤ k) (r : ℕ)
    (i : Finset (TightName k b) × Option (TightName k b)) : 0 ≤ weight k b r i := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  rcases i with ⟨C, _ | a⟩
  · exact pow_nonneg (sub_nonneg.mpr (ratio_le hbk r)) _
  · exact value_nonneg (ratio_nonneg ..) (ratio_le hbk r) a

private theorem score_eq (k b r : ℕ) (S : Finset (TightName k b)) :
    score k b r S = raw k b r S / k.choose r := by
  unfold score raw weightedGain weight
  simp only [div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm ..

private theorem raw_eq (hb : 0 < b) (r : ℕ) (S : Finset (TightName k b)) :
    raw k b r S =
      (k.choose r : ℚ) * (∑ a ∈ S, value (ratio k b r) a) +
      ((S ∩ cores k b).card.choose r : ℚ) * (1 - ∑ a ∈ S, value (ratio k b r) a) := by
  unfold raw
  rw [score_formula _ _ (value_total _ hb), cores_card]

private theorem raw_prior (hr : 1 ≤ r) (hrb : r ≤ b) {m : ℕ} (hm : m ≤ k / b) :
    raw k b r (prior k b m) = (k.choose r : ℚ) * (1 - (1 - ratio k b r) ^ m) := by
  have hb : 0 < b := hr.trans hrb
  rw [raw_eq hb, value_prior _ hb hm, prior_cores hm, card_empty, Nat.choose_eq_zero_of_lt hr]
  simp

private theorem score_prior (hr : 1 ≤ r) (hrb : r ≤ b) (hbk : b ≤ k)
    {m : ℕ} (hm : m ≤ k / b) :
    score k b r (prior k b m) = 1 - (1 - ratio k b r) ^ m := by
  rw [score_eq, raw_prior hr hrb hm, mul_div_cancel_left₀ _
    (Nat.cast_pos.mpr (Nat.choose_pos (hrb.trans hbk))).ne']

private theorem score_cores (hr : 1 ≤ r) (hrb : r ≤ b) (hbk : b ≤ k) :
    score k b r (cores k b) = 1 := by
  rw [score_eq, raw_eq (show 0 < b from hr.trans hrb), inter_self, cores_card,
    ← mul_add, add_sub_cancel, mul_one, div_self (Nat.cast_pos.mpr
      (Nat.choose_pos (hrb.trans hbk))).ne']

private theorem score_opt (hbk : b ≤ k) (r : ℕ) (S : Finset (TightName k b)) :
    score k b r S ≤ score k b r (cores k b) := by
  apply sum_le_sum
  intro i hi
  have hc := (mem_powersetCard.mp (mem_product.mp hi).1).1
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg hbk r i)
  have hwin : gain i (cores k b) = 1 := by
    unfold gain
    rw [ite_eq_left (Or.inl hc)]
  rcases binary i S with h | h <;> simp [h, hwin]

private theorem raw_best (hr : 1 ≤ r) (hrb : r ≤ b) (hbk : b ≤ k)
    {m : ℕ} (hm : m < k / b) (A : Finset (TightName k b))
    (hd : Disjoint A (prior k b m)) (hsize : A.card ≤ b) :
    raw k b r (prior k b m ∪ A) ≤ raw k b r (prior k b (m + 1)) := by
  let p := ratio k b r
  let q := 1 - p
  let N : ℚ := k.choose r
  let j := (A ∩ cores k b).card
  let V := ∑ a ∈ A, value p a
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hb : 0 < b := hr.trans hrb
  have hp : 0 ≤ p := ratio_nonneg ..
  have hp1 : p ≤ 1 := ratio_le hbk r
  have hV : 0 ≤ V := sum_nonneg (fun _ _ => value_nonneg hp hp1 _)
  have hj : j ≤ b := (card_le_card inter_subset_left).trans hsize
  have hu := value_budget hp hp1 hb hd hsize
  have hc := core_budget hr hrb hbk hj m
  rw [raw_prior hr hrb hm, raw_eq hb, union_inter_distrib_right, prior_cores hm.le,
    empty_union, sum_union hd.symm, value_prior _ hb hm.le]
  calc
    _ ≤ N * (1 - q ^ m + V) + (j.choose r : ℚ) * q ^ m := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [← sub_sub, sub_sub_cancel]
      exact sub_le_self _ hV
    _ ≤ N * (1 - q ^ m + V) + N * (j * rate p b m) := add_le_add le_rfl hc
    _ = N * (1 - q ^ m + (V + j * rate p b m)) := by ring
    _ ≤ N * (1 - q ^ m + p * q ^ m) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) hN
    _ = N * (1 - q ^ (m + 1)) := by
      unfold q
      rw [pow_succ]
      ring

private theorem run (hr : 1 ≤ r) (hrb : r ≤ b) (hbk : b ≤ k)
    {m : ℕ} (hm : m ≤ k / b) : GreedyRun (score k b r) b m (prior k b m) := by
  induction m with
  | zero => rw [prior_zero]; exact .start
  | succ m ih =>
    refine .next (ih (Nat.le_of_succ_le hm)) ⟨layer k b m, (prior_disjoint ..).symm,
      (layer_card hm).le, prior_succ .., ?_⟩
    intro A hd hsize
    refine sub_le_sub ?_ le_rfl
    rw [score_eq, score_eq]
    exact div_le_div_of_nonneg_right (raw_best hr hrb hbk hm A hd hsize) (Nat.cast_nonneg _)

end Score

private theorem attained {k b r : ℕ} (hr : 1 ≤ r) (hrb : r ≤ b) (hbk : b ≤ k) :
    ∃ i ∈ tasks (cores k b) r, 0 < weight k b r i ∧
      ∃ W, W.card = r ∧ Witness (gain i) 1 W := by
  have hb : 0 < b := hr.trans hrb
  have hd : 0 < k / b := Nat.div_pos hbk hb
  have hc : r ≤ (cores k b).card := by rw [cores_card]; exact hrb.trans hbk
  obtain ⟨C, hC⟩ := powersetCard_nonempty.mpr hc
  let a : TightName k b := .inr (⟨0, hd⟩, ⟨0, hb⟩)
  have ha : a ∉ cores k b := by
    rw [cores, mem_filter]
    exact fun h => hd.ne h.2
  refine ⟨(C, some a), mem_product.mpr ⟨hC, by simp [labels]⟩, ?_, C,
    (mem_powersetCard.mp hC).2, rank_attained C a (fun h => ha ((mem_powersetCard.mp hC).1 h))⟩
  have hkpos : (0 : ℚ) < k.choose r := Nat.cast_pos.mpr (Nat.choose_pos (hrb.trans hbk))
  have hp : 0 < ratio k b r := div_pos (Nat.cast_pos.mpr (Nat.choose_pos hrb)) hkpos
  apply div_pos _ hkpos
  change 0 < value (ratio k b r) a
  rw [value, show tier a = 0 from rfl, ite_eq_left hd, rate, pow_zero, mul_one]
  exact div_pos hp (Nat.cast_pos.mpr hb)

end Tight

open Tight in
/-- Theorem 6.1, sharpness for every budget. A finite collection of binary tasks with
nonnegative rational weights has witness bound exactly `r` and optimum one.
One tie resolution attains the lower bound by taking all full layers and
leaving the final `k % b` slots unused. -/
theorem batch_greedy_tight {k b r : ℕ}
    (hr : 1 ≤ r) (hrb : r ≤ b) (hbk : b ≤ k) :
    ∃ (I : Finset (Finset (TightName k b) × Option (TightName k b)))
      (w : Finset (TightName k b) × Option (TightName k b) → ℚ)
      (f : Finset (TightName k b) × Option (TightName k b) → Finset (TightName k b) → ℚ)
      (O T : Finset (TightName k b)),
      (∀ i ∈ I, 0 ≤ w i) ∧
      (∀ i ∈ I, Monotone (f i)) ∧
      (∀ i ∈ I, f i ∅ = 0) ∧
      (∀ i ∈ I, ∀ S, f i S = 0 ∨ f i S = 1) ∧
      (∀ i ∈ I, ∀ t, 0 < t → ∀ W, Witness (f i) t W → W.card ≤ r) ∧
      (∃ i ∈ I, 0 < w i ∧ ∃ W, W.card = r ∧ Witness (f i) 1 W) ∧
      O.card = k ∧ weightedGain I w f O = 1 ∧
      (∀ S, weightedGain I w f S ≤ weightedGain I w f O) ∧
      T.card = (k / b) * b ∧ GreedySelection (weightedGain I w f) k b T ∧
      weightedGain I w f T = 1 - (1 - (b.choose r : ℚ) / k.choose r) ^ (k / b) := by
  have hsize : (prior k b (k / b)).card = (k / b) * b := prior_card le_rfl
  have hic : ∀ i ∈ tasks (cores k b) r, i.1.card = r :=
    fun _ hi => (mem_powersetCard.mp (mem_product.mp hi).1).2
  exact ⟨tasks (cores k b) r, weight k b r, gain, cores k b, prior k b (k / b),
    fun i _ => weight_nonneg hbk r i, fun i _ => mono i,
    fun i hi => normalized i (hr.trans_eq (hic i hi).symm),
    fun i _ => binary i, fun i hi _ ht _ hW => rank_le hr (hic i hi) ht hW,
    attained hr hrb hbk, cores_card k b, score_cores hr hrb hbk,
    score_opt hbk r, hsize, ⟨hsize.le.trans (Nat.div_mul_le_self k b), _,
      run hr hrb hbk le_rfl, Finset.Subset.refl _⟩,
    score_prior hr hrb hbk le_rfl⟩

namespace Tight

variable {k b r : ℕ}

/-- Once every layer has been taken, the only additional mass comes
from the required core subsets contained in the new selection. -/
private theorem after_layers (hr : 1 ≤ r) (hrb : r ≤ b) (hbk : b ≤ k)
    {A : Finset (TightName k b)} (hd : Disjoint A (prior k b (k / b))) :
    score k b r (prior k b (k / b) ∪ A) =
      1 - (1 - ratio k b r) ^ (k / b) * (1 - ratio k (A ∩ cores k b).card r) := by
  have hb : 0 < b := hr.trans hrb
  have hz : (∑ a ∈ A, value (ratio k b r) a) = 0 := by
    apply sum_eq_zero
    intro a ha
    have ht : ¬tier a < k / b :=
      fun h => disjoint_iff_ne.mp hd a ha a (mem_filter.mpr ⟨mem_univ _, h⟩) rfl
    rw [value, ite_eq_right ht]
  have hk : (k.choose r : ℚ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (hrb.trans hbk))).ne'
  rw [score_eq, raw_eq hb, sum_union hd.symm, hz, add_zero, value_prior _ hb le_rfl,
    union_inter_distrib_right, prior_cores le_rfl, empty_union, add_div, mul_div_cancel_left₀ _ hk]
  unfold ratio
  ring

private theorem best_remainder (hr : 1 ≤ r) (hrb : r ≤ b) (hbk : b ≤ k)
    {A : Finset (TightName k b)} (hA : A ⊆ cores k b) (hsize : A.card = k % b) :
    GreedyStep (score k b r) (k % b) (prior k b (k / b)) (prior k b (k / b) ∪ A) := by
  have hd : Disjoint A (prior k b (k / b)) :=
    disjoint_of_subset_left hA (disjoint_iff_inter_eq_empty.mpr (prior_cores le_rfl)).symm
  refine ⟨A, hd, hsize.le, rfl, ?_⟩
  intro B hB hb
  refine sub_le_sub ?_ le_rfl
  rw [after_layers hr hrb hbk hB, after_layers hr hrb hbk hd, inter_eq_left.mpr hA, hsize]
  have hj : (B ∩ cores k b).card ≤ k % b := (card_le_card inter_subset_left).trans hb
  have hratio : ratio k (B ∩ cores k b).card r ≤ ratio k (k % b) r :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose _ hj))
      (Nat.cast_nonneg _)
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hratio)
    (pow_nonneg (sub_nonneg.mpr (ratio_le hbk r)) _))

end Tight

open Tight in
/-- The same rational instance attains the strengthened bound for a best
remainder step. Any choice of exactly `k % b` core names after all layers
spends the full budget and is a maximizing final batch. -/
theorem batch_greedy_remainder_tight {k b r : ℕ}
    (hr : 1 ≤ r) (hrb : r ≤ b) (hbk : b ≤ k) :
    ∃ (I : Finset (Finset (TightName k b) × Option (TightName k b)))
      (w : Finset (TightName k b) × Option (TightName k b) → ℚ)
      (f : Finset (TightName k b) × Option (TightName k b) → Finset (TightName k b) → ℚ)
      (O T : Finset (TightName k b)),
      (∀ i ∈ I, 0 ≤ w i) ∧
      (∀ i ∈ I, Monotone (f i)) ∧
      (∀ i ∈ I, f i ∅ = 0) ∧
      (∀ i ∈ I, ∀ S, f i S = 0 ∨ f i S = 1) ∧
      (∀ i ∈ I, ∀ t, 0 < t → ∀ W, Witness (f i) t W → W.card ≤ r) ∧
      (∃ i ∈ I, 0 < w i ∧ ∃ W, W.card = r ∧ Witness (f i) 1 W) ∧
      O.card = k ∧ weightedGain I w f O = 1 ∧
      (∀ S, weightedGain I w f S ≤ weightedGain I w f O) ∧
      T.card = k ∧
      (∃ S, GreedyRun (weightedGain I w f) b (k / b) S ∧
        GreedyStep (weightedGain I w f) (k % b) S T) ∧
      weightedGain I w f T = 1 - (1 - (b.choose r : ℚ) / k.choose r) ^ (k / b) *
        (1 - ((k % b).choose r : ℚ) / k.choose r) := by
  have hcap : k % b ≤ (cores k b).card := (Nat.mod_le k b).trans_eq (cores_card k b).symm
  obtain ⟨A, hA, ha⟩ := exists_subset_card_eq hcap
  have hd : Disjoint A (prior k b (k / b)) :=
    disjoint_of_subset_left hA (disjoint_iff_inter_eq_empty.mpr (prior_cores le_rfl)).symm
  have hsize : (prior k b (k / b) ∪ A).card = k := by
    rw [card_union_of_disjoint hd.symm, prior_card le_rfl, ha, Nat.mul_comm, Nat.div_add_mod]
  have hic : ∀ i ∈ tasks (cores k b) r, i.1.card = r :=
    fun _ hi => (mem_powersetCard.mp (mem_product.mp hi).1).2
  refine ⟨tasks (cores k b) r, weight k b r, gain, cores k b, prior k b (k / b) ∪ A,
    fun i _ => weight_nonneg hbk r i, fun i _ => mono i,
    fun i hi => normalized i (hr.trans_eq (hic i hi).symm),
    fun i _ => binary i, fun i hi _ ht _ hW => rank_le hr (hic i hi) ht hW,
    attained hr hrb hbk, cores_card k b, score_cores hr hrb hbk,
    score_opt hbk r, hsize, ⟨_, run hr hrb hbk le_rfl, best_remainder hr hrb hbk hA ha⟩, ?_⟩
  have heq := after_layers hr hrb hbk hd
  rw [inter_eq_left.mpr hA, ha] at heq
  exact heq

end MCCTheory.Reuse
