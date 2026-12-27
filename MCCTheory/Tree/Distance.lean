module

public import MCCTheory.Tree.Rank

/-!
Local characterization of the distance labels in Section 4. We represent
a labeling by a function on edge sets and inspect it only at tree vertices.
-/

@[expose] public section
namespace MCCTheory.Tree
open Finset

variable {E : Type*} [DecidableEq E] {x y : Finset E}

theorem gap_eq_zero_iff : gap x y = 0 ↔ x = y := by
  simp only [gap, Nat.add_eq_zero_iff, card_eq_zero, sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Finset.Subset.antisymm h.1 h.2, by rintro rfl; simp⟩

private theorem nearestGap_triangle (C : Finset (Finset E)) (x y : Finset E) :
    nearestGap C x ≤ nearestGap C y + gap y x := by
  obtain ⟨c, hc, heq⟩ := nearestGap_attained C y
  rw [heq]
  exact (nearestGap_le hc).trans (gap_triangle c y x)

private theorem nearestGap_zero {C : Finset (Finset E)} :
    nearestGap C x = 0 ↔ x ∈ insert ∅ C := by
  constructor
  · intro h
    obtain ⟨c, hc, heq⟩ := nearestGap_attained C x
    rwa [← gap_eq_zero_iff.mp (heq.symm.trans h)]
  · intro h
    exact Nat.eq_zero_of_le_zero ((nearestGap_le h).trans (gap_self x).le)

namespace Rooted
variable {T : Rooted E}

/-- Either direction along one physical edge. -/
def Adjacent (T : Rooted E) (x y : Finset E) : Prop :=
  ∃ e, (x = T.before e ∧ y = T.tip e) ∨ (x = T.tip e ∧ y = T.before e)

theorem Adjacent.symm (h : T.Adjacent x y) : T.Adjacent y x := by
  obtain ⟨e, h | h⟩ := h
  · exact ⟨e, Or.inr h.symm⟩
  · exact ⟨e, Or.inl h.symm⟩

theorem Adjacent.right (h : T.Adjacent x y) : T.Vertex y := by
  obtain ⟨e, h | h⟩ := h
  · exact .inr ⟨e, h.2⟩
  · exact h.2.symm ▸ T.parent e

theorem Adjacent.gap_one (h : T.Adjacent x y) : gap x y = 1 := by
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact gap_tip T e
  · rw [gap_comm, gap_tip]

/-- At a nonterminal point of a shortest path, one edge removes exactly one
mismatch. Follow the target prefix downward, or remove an off-path edge. -/
theorem adjacent_closer (hx : T.Vertex x) (hy : T.Vertex y) (h : 0 < gap x y) :
    ∃ z, T.Adjacent x z ∧ gap z y + 1 = gap x y := by
  by_cases hs : x ⊆ y
  · have hcard := gap_of_subset hs
    obtain ⟨z, hz, hzy, hzc⟩ := prefix_of_card hy (x.card + 1) (by omega)
    have hxz : x ⊆ z := (comparable hx hz hy hs hzy).resolve_right
      fun hle => by have := card_le_card hle; omega
    have hgap := gap_of_subset hzy
    obtain rfl | ⟨e, rfl⟩ := hz
    · simp at hzc
    have hlt : x ⊂ T.tip e := ⟨hxz, fun hle => by have := card_le_card hle; omega⟩
    refine ⟨T.tip e, ⟨e, .inl ⟨?_, rfl⟩⟩, by omega⟩
    apply eq_of_subset_of_card_le (strict_prefix hx hlt)
    rw [tip, card_insert_of_notMem (T.fresh _)] at hzc
    omega
  · obtain rfl | ⟨e, rfl⟩ := hx
    · exact (hs (empty_subset _)).elim
    have he : e ∉ y := fun he => hs (tip_subset hy he)
    refine ⟨T.before e, ⟨e, .inr ⟨rfl, rfl⟩⟩, ?_⟩
    rw [gap, gap, tip, insert_sdiff_of_notMem _ he, sdiff_insert_of_notMem he,
      card_insert_of_notMem (fun hmem => T.fresh e (mem_sdiff.mp hmem).1)]
    omega

/-- The one-sided inequality applies to every ordered adjacent pair. -/
structure Labels (T : Rooted E) (a : Finset E → ℕ) : Prop where
  root : a ∅ = 0
  lip : ∀ ⦃x y⦄, T.Adjacent x y → a x ≤ a y + 1
  descent : ∀ ⦃x⦄, T.Vertex x → 0 < a x → ∃ y, T.Adjacent x y ∧ a y + 1 = a x

variable {a : Finset E → ℕ}

/-- The local edge inequalities extend to all pairs of vertices. -/
theorem Labels.le_add_gap (ha : T.Labels a) (hx : T.Vertex x) (hy : T.Vertex y) :
    a x ≤ a y + gap x y := by
  induction n : gap x y generalizing x with
  | zero =>
    obtain rfl := gap_eq_zero_iff.mp n
    simp
  | succ n ih =>
    obtain ⟨z, hadj, hstep⟩ := adjacent_closer hx hy (by omega)
    have := ih hadj.right (by omega)
    exact (ha.lip hadj).trans (by omega)

/-- A descending chain ends at a zero in at most the prescribed distance. -/
private theorem Labels.reach_zero (ha : T.Labels a) (hx : T.Vertex x) :
    ∃ c, T.Vertex c ∧ a c = 0 ∧ gap c x ≤ a x := by
  induction n : a x generalizing x with
  | zero => exact ⟨x, hx, n, (gap_self x).le⟩
  | succ n ih =>
    obtain ⟨y, hy, hstep⟩ := ha.descent hx (by omega)
    obtain ⟨c, hc, hzero, hd⟩ := ih hy.right (by omega)
    refine ⟨c, hc, hzero, (gap_triangle c y x).trans ?_⟩
    rw [hy.symm.gap_one]
    omega

/-- Every set of nonroot centers yields legal local labels. -/
theorem labels_nearestGap {C : Finset (Finset E)} (hc : ∀ c ∈ C, T.Vertex c ∧ c ≠ ∅) :
    T.Labels (nearestGap C) := by
  refine ⟨nearestGap_zero.mpr (mem_insert_self ..), ?_, ?_⟩
  · intro x y h
    simpa only [h.symm.gap_one] using nearestGap_triangle C x y
  · intro x hx h
    obtain ⟨c, hmem, heq⟩ := nearestGap_attained C x
    have hv : T.Vertex c := by
      rcases mem_insert.mp hmem with rfl | hc'
      · exact .inl rfl
      · exact (hc c hc').1
    rw [gap_comm] at heq
    obtain ⟨y, hadj, hg⟩ := adjacent_closer hx hv (heq ▸ h)
    have hle := nearestGap_le (p := y) hmem
    rw [gap_comm] at hle
    have hlo := nearestGap_triangle C x y
    rw [hadj.symm.gap_one] at hlo
    exact ⟨y, hadj, by omega⟩

/-- The free root bounds each label by its depth. -/
theorem Labels.le_depth (ha : T.Labels a) (hx : T.Vertex x) : a x ≤ x.card := by
  simpa only [gap_empty, ha.root, zero_add] using ha.le_add_gap hx (.inl rfl)

variable [Fintype E]

/-- The nonroot zero vertices of a labeling. Only tips can be charged. -/
def zeroCenters (T : Rooted E) (a : Finset E → ℕ) : Finset (Finset E) :=
  (univ.image T.tip).filter fun x => a x = 0

theorem mem_zeroCenters : x ∈ T.zeroCenters a ↔ T.Vertex x ∧ x ≠ ∅ ∧ a x = 0 := by
  constructor
  · intro h
    obtain ⟨he, hzero⟩ := mem_filter.mp h
    obtain ⟨e, _, rfl⟩ := mem_image.mp he
    exact ⟨.inr ⟨e, rfl⟩, (Finset.insert_nonempty e (T.before e)).ne_empty, hzero⟩
  · rintro ⟨hx, hne, hzero⟩
    obtain ⟨e, rfl⟩ := hx.resolve_left hne
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ e), hzero⟩

theorem zeroCenters_valid (T : Rooted E) (a : Finset E → ℕ) :
    ∀ c ∈ T.zeroCenters a, T.Vertex c ∧ c ≠ ∅ := by
  intro c hc
  exact ⟨(mem_zeroCenters.mp hc).1, (mem_zeroCenters.mp hc).2.1⟩

/-- Reading the zero labels of a distance function recovers the centers exactly. -/
theorem zeroCenters_nearestGap {C : Finset (Finset E)} (hc : ∀ c ∈ C, T.Vertex c ∧ c ≠ ∅) :
    T.zeroCenters (nearestGap C) = C := by
  ext c
  rw [mem_zeroCenters, nearestGap_zero, mem_insert]
  exact ⟨fun h => h.2.2.resolve_left h.2.1,
    fun h => ⟨(hc c h).1, (hc c h).2, Or.inr h⟩⟩

/-- Local labels equal the distances to their own zeros. -/
theorem Labels.eq_nearestGap (ha : T.Labels a) (hx : T.Vertex x) :
    a x = nearestGap (T.zeroCenters a) x := by
  apply le_antisymm
  · obtain ⟨c, hc, heq⟩ := nearestGap_attained (T.zeroCenters a) x
    have hc' : T.Vertex c ∧ a c = 0 := by
      rcases mem_insert.mp hc with rfl | hc
      · exact ⟨.inl rfl, ha.root⟩
      · exact ⟨(mem_zeroCenters.mp hc).1, (mem_zeroCenters.mp hc).2.2⟩
    rw [heq, gap_comm]
    simpa only [hc'.2, zero_add] using ha.le_add_gap hx hc'.1
  · obtain ⟨c, hv, hz, hd⟩ := ha.reach_zero hx
    refine (nearestGap_le ?_).trans hd
    by_cases h : c = ∅
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_zeroCenters.mpr ⟨hv, h, hz⟩))

/-- Proposition 4.1, the local characterization. Values on nonvertices
play no role in either direction. -/
theorem labels_iff_distance (T : Rooted E) (a : Finset E → ℕ) :
    T.Labels a ↔ ∀ x, T.Vertex x → a x = nearestGap (T.zeroCenters a) x := by
  refine ⟨fun ha _ hx => ha.eq_nearestGap hx, ?_⟩
  intro h
  have hb := labels_nearestGap (T.zeroCenters_valid a)
  constructor
  · exact (h ∅ (.inl rfl)).trans hb.root
  · intro x y hxy
    rw [h x hxy.symm.right, h y hxy.right]
    exact hb.lip hxy
  · intro x hx ha
    rw [h x hx] at ha
    obtain ⟨y, hy, hd⟩ := hb.descent hx ha
    exact ⟨y, hy, by rwa [h x hx, h y hy.right]⟩

end Rooted
end MCCTheory.Tree
