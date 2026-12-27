module

public import MCCTheory.Tree.Cut
public import MCCTheory.Tree.Paths
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
Lemma 3.2. A nontrivial relation among approximate rows would give a
combination of exact path vectors supported on at most the sum of the radii.
Cuts at concentric balls force strictly more edges than that.
-/

@[expose] public section
namespace MCCTheory.Tree

variable {I E V K : Type*} [DecidableEq E]

/-- For disjoint balls, the inner layers require distinct edges. One crossing
at the outermost layer of any one ball is outside all these inner edges. -/
private theorem count_crossings (S : Finset I) (hS : S.Nonempty)
    (edges : Finset E) (u v : E → V) (D : I → V → ℕ) (r : I → ℕ)
    (hsep : ∀ i j, i ≠ j → ∀ x, D i x ≤ r i → D j x ≤ r j → False)
    (hstep : ∀ i e, D i (u e) ≤ D i (v e) + 1 ∧ D i (v e) ≤ D i (u e) + 1)
    (hcross : ∀ i ∈ S, ∀ t ≤ r i, ∃ e ∈ edges,
      (D i (u e) ≤ t ∧ ¬ D i (v e) ≤ t) ∨ (¬ D i (u e) ≤ t ∧ D i (v e) ≤ t)) :
    ∑ i ∈ S, r i < edges.card := by
  let inner (i : I) := edges.filter fun e => D i (u e) ≤ r i ∧ D i (v e) ≤ r i
  have hsize : ∀ i ∈ S, r i ≤ (inner i).card := by
    intro i hi
    rw [← Finset.card_range (r i)]
    apply Finset.card_le_card_of_surjOn fun e => min (D i (u e)) (D i (v e))
    intro t ht
    have ht' := Finset.mem_range.mp ht
    obtain ⟨e, he, hc⟩ := hcross i hi t ht'.le
    obtain ⟨hu, hv⟩ := hstep i e
    exact ⟨e, Finset.mem_filter.mpr ⟨he, by omega⟩, by dsimp only; omega⟩
  have hd : (S : Set I).PairwiseDisjoint inner := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun e hei hej => ?_
    exact hsep i j hij (u e) (Finset.mem_filter.mp hei).2.1 (Finset.mem_filter.mp hej).2.1
  have hsub : S.biUnion inner ⊂ edges := by
    refine ⟨Finset.biUnion_subset.mpr fun i _ => Finset.filter_subset _ _, ?_⟩
    intro h
    obtain ⟨i, hi⟩ := hS
    obtain ⟨e, he, hc⟩ := hcross i hi (r i) le_rfl
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (h he)
    obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp hj).2
    by_cases hij : i = j
    · subst j
      exact hc.elim (fun p => p.2 hv) (fun p => p.1 hu)
    · exact hc.elim (fun p => hsep i j hij (u e) p.1 hu) (fun p => hsep i j hij (v e) p.2 hv)
  exact lt_of_le_of_lt (Finset.sum_le_sum hsize)
    ((Finset.card_biUnion hd) ▸ Finset.card_lt_card hsub)

variable [Fintype E] [Field K]

/-- On one root path, the net flow into a set is the indicator at the terminal
minus the indicator at the root. -/
theorem cut_path (T : Rooted E) (B : Finset (Finset E)) {p : Finset E} (hp : T.Vertex p) :
    cutSum Finset.univ T.before T.tip B (incidence K p) =
      incidence K B p - incidence K B ∅ := by
  unfold cutSum
  change (∑ e, (incidence K B (T.tip e) - incidence K B (T.before e)) *
    (if e ∈ p then (1 : K) else 0)) = _
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  refine Rooted.vertex_induction (P := fun q =>
    (∑ e ∈ q, (incidence K B (T.tip e) - incidence K B (T.before e))) =
      incidence K B q - incidence K B ∅) ?_ ?_ hp
  · simp
  · intro e ih
    rw [Rooted.tip, Finset.sum_insert (T.fresh e), ih, sub_add_sub_cancel]
    rfl

private theorem cut_combination (T : Rooted E) (B : Finset (Finset E))
    (S : Finset I) (a : I → K) (p : I → Finset E) (hp : ∀ i, T.Vertex (p i)) :
    cutSum Finset.univ T.before T.tip B (fun e => ∑ i ∈ S, a i * incidence K (p i) e) =
      ∑ i ∈ S, a i * (incidence K B (p i) - incidence K B ∅) := by
  unfold cutSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← cut_path T B (hp i)]
  unfold cutSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Every layer, including the outer boundary, has a nonzero crossing edge.
Here the path combination is only required to vanish outside `edges`. -/
private theorem layers_cross (T : Rooted E)
    (p : I → Finset E) (hp : ∀ i, T.Vertex (p i)) (r : I → ℕ)
    (hroot : ∀ i, r i < (p i).card)
    (hsep : ∀ i j, i ≠ j → r i + r j < gap (p i) (p j))
    (S : Finset I) (a : I → K) (ha : ∀ i ∈ S, a i ≠ 0)
    (edges : Finset E) (hedges : ∀ e, (∑ i ∈ S, a i * incidence K (p i) e) ≠ 0 → e ∈ edges)
    (i : I) (hi : i ∈ S) (t : ℕ) (ht : t ≤ r i) :
    ∃ e ∈ edges, (gap (p i) (T.before e) ≤ t ∧ ¬ gap (p i) (T.tip e) ≤ t) ∨
      (¬ gap (p i) (T.before e) ≤ t ∧ gap (p i) (T.tip e) ≤ t) := by
  let B := (insert ∅ (Finset.univ.image T.tip)).filter fun x => gap (p i) x ≤ t
  have hB : ∀ {x}, T.Vertex x → (x ∈ B ↔ gap (p i) x ≤ t) := by
    rintro x (rfl | ⟨d, rfl⟩)
    · simp [B]
    · have hd : T.tip d ∈ Finset.univ.image T.tip :=
        Finset.mem_image_of_mem T.tip (Finset.mem_univ d)
      simp [B, hd]
  have hzero : ∅ ∉ B := by
    rw [hB (Or.inl rfl), gap_empty]
    exact not_le.mpr (lt_of_le_of_lt ht (hroot i))
  have heq : cutSum Finset.univ T.before T.tip B
      (fun e => ∑ j ∈ S, a j * incidence K (p j) e) = a i := by
    rw [cut_combination T B S a p hp, Finset.sum_eq_single_of_mem i hi]
    · have hin : p i ∈ B := (hB (hp i)).mpr (by simp)
      simp [incidence, hzero, hin]
    · intro j _ hji
      have hout : p j ∉ B := by
        rw [hB (hp j)]
        have := hsep i j hji.symm
        omega
      simp [incidence, hzero, hout]
  obtain ⟨e, _, hne, hc⟩ := exists_crossing_of_cut_ne_zero (heq ▸ ha i hi)
  exact ⟨e, hedges e hne, by
    rwa [hB (T.parent e), hB (show T.Vertex (T.tip e) from Or.inr ⟨e, rfl⟩)] at hc⟩

/-- A combination with nonzero coefficients on a nonempty family of separated
paths needs more edges than the sum of the radii. -/
theorem support_strict (T : Rooted E)
    (p : I → Finset E) (hp : ∀ i, T.Vertex (p i)) (r : I → ℕ)
    (hroot : ∀ i, r i < (p i).card)
    (hsep : ∀ i j, i ≠ j → r i + r j < gap (p i) (p j))
    (S : Finset I) (hS : S.Nonempty) (a : I → K) (ha : ∀ i ∈ S, a i ≠ 0)
    (edges : Finset E) (hedges : ∀ e, (∑ i ∈ S, a i * incidence K (p i) e) ≠ 0 → e ∈ edges) :
    ∑ i ∈ S, r i < edges.card := by
  refine count_crossings S hS edges T.before T.tip (fun i x => gap (p i) x) r ?_ ?_
    (layers_cross T p hp r hroot hsep S a ha edges hedges)
  · intro i j hij x hi hj
    have h := gap_triangle (p i) x (p j)
    rw [gap_comm x (p j)] at h
    exact (hsep i j hij).not_ge (le_trans h (Nat.add_le_add hi hj))
  · intro i e
    constructor
    · simpa only [gap_comm (T.tip e) (T.before e), gap_tip] using
        gap_triangle (p i) (T.tip e) (T.before e)
    · simpa only [gap_tip] using gap_triangle (p i) (T.before e) (T.tip e)

/-- Lemma 3.2. Arbitrary field-valued approximations to path vectors are
linearly independent if their error balls are disjoint and miss the root. -/
theorem separated_independent [DecidableEq K] (T : Rooted E)
    (p : I → Finset E) (hp : ∀ i, T.Vertex (p i)) (r : I → ℕ) (q : I → E → K)
    (hq : ∀ i, errors (p i) (q i) ≤ r i) (hroot : ∀ i, r i < (p i).card)
    (hsep : ∀ i j, i ≠ j → r i + r j < gap (p i) (p j)) :
    LinearIndependent K q := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s a hrel i hi
  by_contra hne
  let S := s.filter fun j => a j ≠ 0
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  have ha : ∀ j ∈ S, a j ≠ 0 := fun _ hj => (Finset.mem_filter.mp hj).2
  let bad (j : I) := Finset.univ.filter fun e => q j e ≠ incidence K (p j) e
  have hcard : (S.biUnion bad).card ≤ ∑ j ∈ S, r j :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun j _ => hq j)
  apply (support_strict T p hp r hroot hsep S hS a ha (S.biUnion bad) ?_).not_ge hcard
  intro e hflow
  by_contra hout
  apply hflow
  calc
    _ = ∑ j ∈ S, a j * q j e := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hgood : q j e = incidence K (p j) e := by
        by_contra hbad
        exact hout (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr
          ⟨Finset.mem_univ e, hbad⟩⟩)
      rw [hgood]
    _ = ∑ j ∈ s, a j * q j e := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j hj hnot
      have hzero : a j = 0 := by simpa [S, hj] using hnot
      simp [hzero]
    _ = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
        congrFun hrel e

omit [Fintype E] in
private theorem overlap_of_gap {T : Rooted E} {p q : Finset E} {r s : ℕ}
    (hp : T.Vertex p) (hq : T.Vertex q) (hr : r < p.card)
    (hdeep : q.card + r ≤ p.card + s) (hgap : gap p q ≤ r + s) :
    ∃ x, T.Vertex x ∧ gap x p ≤ r ∧ gap x q ≤ s := by
  obtain ⟨x, hx, hs, hc⟩ := Rooted.prefix_of_card hp (p.card - r) (Nat.sub_le ..)
  exact ⟨x, hx, by have := gap_of_subset hs; omega,
    Rooted.top_hits hp hq hx hs (by omega) (by omega) hgap⟩

/-- Lemma 3.2 with the hypothesis directly phrased as disjointness on tree vertices. -/
theorem disjoint_balls_independent [DecidableEq K] (T : Rooted E)
    (p : I → Finset E) (hp : ∀ i, T.Vertex (p i)) (r : I → ℕ) (q : I → E → K)
    (hq : ∀ i, errors (p i) (q i) ≤ r i) (hroot : ∀ i, r i < (p i).card)
    (hdisj : ∀ i j, i ≠ j → ∀ x, T.Vertex x → gap x (p i) ≤ r i → gap x (p j) ≤ r j → False) :
    LinearIndependent K q := by
  apply separated_independent T p hp r q hq hroot
  intro i j hij
  by_contra! hgap
  rcases le_total ((p j).card + r i) ((p i).card + r j) with hi | hj
  · obtain ⟨x, hx, hxi, hxj⟩ := overlap_of_gap (hp i) (hp j) (hroot i) hi hgap
    exact hdisj i j hij x hx hxi hxj
  · rw [gap_comm, add_comm] at hgap
    obtain ⟨x, hx, hxj, hxi⟩ := overlap_of_gap (hp j) (hp i) (hroot j) hj hgap
    exact hdisj i j hij x hx hxi hxj

end MCCTheory.Tree
