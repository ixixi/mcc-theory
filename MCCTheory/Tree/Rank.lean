module

public import MCCTheory.Tree.Centers
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Corollary 3.4. The rows here have only edge coordinates. Copying the nearest
center's path gives the exact distance in coefficient mismatches, and the
empty path contributes zero to the rank.
-/

@[expose] public section
namespace MCCTheory.Tree
open Finset

variable {E I : Type*} [DecidableEq E]

/-- Distance to the nearest center, with the root always available. -/
def nearestGap (C : Finset (Finset E)) (p : Finset E) : ℕ :=
  (insert ∅ C).inf' (insert_nonempty _ _) (fun c => gap c p)

theorem nearestGap_le {C : Finset (Finset E)} {p c : Finset E} (hc : c ∈ insert ∅ C) :
    nearestGap C p ≤ gap c p :=
  Finset.inf'_le (fun x => gap x p) hc

theorem nearestGap_attained (C : Finset (Finset E)) (p : Finset E) :
    ∃ c ∈ insert ∅ C, nearestGap C p = gap c p :=
  Finset.exists_mem_eq_inf' (insert_nonempty ∅ C) (fun x => gap x p)

variable [Fintype E] [Fintype I]

omit [DecidableEq E] [Fintype I] in
/-- The number of independent rows in any indexed subfamily is bounded by rank. -/
private theorem rows_card_le_rank {K : Type*} [Field K] (Q : Matrix I E K)
    (R : Finset I) (h : LinearIndependent K (fun i : R => Q i.val)) : R.card ≤ Q.rank := by
  have h' : LinearIndependent K (Q.submatrix (fun i : R => i.val) id).row := h
  simpa only [h'.rank_matrix, Fintype.card_coe] using
    Q.rank_submatrix_le (fun i : R => i.val) id

/-- The nearest-center copy has low rank and attains every row distance
simultaneously, even if the center set is empty. -/
theorem copy_nearest (K : Type*) [Field K] [DecidableEq K]
    (C : Finset (Finset E)) (p : I → Finset E) :
    ∃ Q : Matrix I E K, Q.rank ≤ C.card ∧
      ∀ i, errors (p i) (Q i) = nearestGap C (p i) := by
  choose u hu heq using fun i => nearestGap_attained C (p i)
  let Q : Matrix I E K := Matrix.of fun i => incidence K (u i)
  refine ⟨Q, ?_, fun i => (errors_incidence K (p i) (u i)).trans (heq i).symm⟩
  let b : C → E → K := fun c => incidence K c.val
  rw [← Matrix.finrank_span_range_row]
  have hspan : Submodule.span K (Set.range Q.row) ≤ Submodule.span K (Set.range b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change incidence K (u i) ∈ Submodule.span K (Set.range b)
    rcases mem_insert.mp (hu i) with hi | hi
    · rw [hi, show incidence K (∅ : Finset E) = 0 from by ext; simp [incidence]]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨u i, hi⟩, rfl⟩
  exact (Submodule.finrank_mono hspan).trans
    ((finrank_range_le_card (R := K) b).trans (Fintype.card_coe C).le)

variable {T : Rooted E} {p : I → Finset E}

/-- Corollary 3.4, with separate error caps for every row. The root is
free, so a ball containing it requires no nonroot center. -/
theorem rank_approx_iff (K : Type*) [Field K] [DecidableEq K]
    (hp : ∀ i, T.Vertex (p i)) (s : ℕ) (r : I → ℕ) :
    (∃ Q : Matrix I E K, Q.rank ≤ s ∧ ∀ i, errors (p i) (Q i) ≤ r i) ↔
    ∃ C : Finset (Finset E), (∀ c ∈ C, T.Vertex c ∧ c ≠ ∅) ∧ C.card ≤ s ∧
      ∀ i, ∃ c ∈ insert ∅ C, gap c (p i) ≤ r i := by
  constructor
  · rintro ⟨Q, hQ, hq⟩
    exact centers_of_approx hp (fun R h => (rows_card_le_rank Q R h).trans hQ) hq
  · rintro ⟨C, _, hc, hcov⟩
    obtain ⟨Q, hQ, heq⟩ := copy_nearest K C p
    refine ⟨Q, hQ.trans hc, fun i => ?_⟩
    obtain ⟨c, hmem, hd⟩ := hcov i
    exact (heq i).le.trans ((nearestGap_le hmem).trans hd)

/-- Corollary 3.4, weighted form. Both cost sets have the same *attained*
least element, even for an infinite coefficient field. Only the family of
center sets needs a finite search. -/
theorem rank_weighted_min (K : Type*) [Field K] [DecidableEq K]
    {W : Type*} [CommSemiring W] [LinearOrder W] [IsStrictOrderedRing W]
    (hp : ∀ i, T.Vertex (p i)) (s : ℕ) (w : I → W) (hw : ∀ i, 0 ≤ w i) :
    ∃ m : W,
      IsLeast {v | ∃ Q : Matrix I E K, Q.rank ≤ s ∧
        (∑ i, w i * (errors (p i) (Q i) : W)) = v} m ∧
      IsLeast {v | ∃ C : Finset (Finset E), (∀ c ∈ C, T.Vertex c ∧ c ≠ ∅) ∧
        C.card ≤ s ∧ (∑ i, w i * (nearestGap C (p i) : W)) = v} m := by
  classical
  let valid (C : Finset (Finset E)) := (∀ c ∈ C, T.Vertex c ∧ c ≠ ∅) ∧ C.card ≤ s
  let choices := Finset.univ.filter valid
  let cost (C : Finset (Finset E)) := ∑ i, w i * (nearestGap C (p i) : W)
  have hchoices : choices.Nonempty := ⟨∅, by simp [choices, valid]⟩
  obtain ⟨C, hc, hmin⟩ := choices.exists_min_image cost hchoices
  obtain ⟨hvert, hsize⟩ := (mem_filter.mp hc).2
  have hbest : ∀ D, valid D → cost C ≤ cost D :=
    fun D hd => hmin D (mem_filter.mpr ⟨mem_univ _, hd⟩)
  refine ⟨cost C, ⟨?_, ?_⟩, ⟨⟨C, hvert, hsize, rfl⟩, ?_⟩⟩
  · obtain ⟨Q, hQ, hdist⟩ := copy_nearest K C p
    refine ⟨Q, hQ.trans hsize, ?_⟩
    simp only [cost, hdist]
  · rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨D, hv, hs, hcov⟩ :=
      (rank_approx_iff K hp s (fun i => errors (p i) (Q i))).mp ⟨Q, hQ, fun _ => le_rfl⟩
    refine (hbest D ⟨hv, hs⟩).trans (Finset.sum_le_sum fun i _ => ?_)
    obtain ⟨c, hmem, hd⟩ := hcov i
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((nearestGap_le hmem).trans hd)) (hw i)
  · rintro _ ⟨D, hv, hs, rfl⟩
    exact hbest D ⟨hv, hs⟩

end MCCTheory.Tree
