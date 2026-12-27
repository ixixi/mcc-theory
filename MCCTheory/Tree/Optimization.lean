module

public import MCCTheory.Tree.Distance
public import MCCTheory.Circuit.Characterization

/-!
The price ledger of equation (3). We prove attainment and compare against
all two-stage circuits. The finite minimization below is an existence proof
and does not count the operations of the dynamic program.
-/

@[expose] public section
namespace MCCTheory.Tree
open Finset Circuit

variable {E I W : Type*} [DecidableEq E] [Fintype E] {T : Rooted E}
variable {p : I → Finset E} {C : Finset (Finset E)}

omit [Fintype E] in
/-- The incoming edge of a subtree is charged exactly when some center
has its lower endpoint as a prefix. The charge is independent of multiplicity. -/
theorem mem_shared_iff (hc : ∀ c ∈ C, T.Vertex c ∧ c ≠ ∅) (e : E) :
    e ∈ C.biUnion id ↔ ∃ c ∈ C, T.tip e ⊆ c := by
  rw [mem_biUnion]
  exact ⟨fun ⟨c, h, he⟩ => ⟨c, h, Rooted.tip_subset (hc c h).1 he⟩,
    fun ⟨c, h, hs⟩ => ⟨c, h, hs (mem_insert_self ..)⟩⟩

/-- A local labeling can be used instead of the distance constraints of (3). -/
theorem Rooted.Labels.covers_iff {d : Finset E → ℕ} (hd : T.Labels d)
    (hp : ∀ i, T.Vertex (p i)) (r : I → ℕ) :
    Covers T p r (T.zeroCenters d) ↔ ∀ i, d (p i) ≤ r i := by
  constructor
  · intro h i
    obtain ⟨c, hc, hgap⟩ := h.2 i
    rw [hd.eq_nearestGap (hp i)]
    exact (nearestGap_le hc).trans hgap
  · refine fun h => ⟨T.zeroCenters_valid d, fun i => ?_⟩
    obtain ⟨c, hc, heq⟩ := nearestGap_attained (T.zeroCenters d) (p i)
    exact ⟨c, hc, by rw [← heq, ← hd.eq_nearestGap (hp i)]; exact h i⟩

variable [Fintype I] [CommSemiring W] [LinearOrder W] [IsStrictOrderedRing W]

/-- Charge for exported slots, prelude gates, and row-private gates. -/
def budgetCost (a b : W) (w : I → W) (k h : ℕ) (g : I → ℕ) : W :=
  a * (k : W) + b * (h : W) + ∑ i, w i * (g i : W)

variable {a b : W} {w : I → W}

theorem budgetCost_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i)
    {k k' h h' : ℕ} {g g' : I → ℕ} (hk : k ≤ k') (hh : h ≤ h') (hg : ∀ i, g i ≤ g' i) :
    budgetCost a b w k h g ≤ budgetCost a b w k' h' g' :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) ha)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) hb))
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hg i)) (hw i))

/-- Feasible allocations of the global mismatch budget form a finite set. -/
private theorem allocations (I : Type*) [Fintype I] (D : ℕ) :
    ∃ A : Finset (I → ℕ), ∀ ε, ε ∈ A ↔ ∑ i, ε i ≤ D := by
  classical
  let box := Fintype.piFinset fun _ : I => range (D + 1)
  refine ⟨box.filter (fun ε => ∑ i, ε i ≤ D), fun ε => ?_⟩
  rw [mem_filter]
  refine ⟨And.right, fun h => ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_, h⟩⟩
  exact Nat.lt_succ_of_le ((single_le_sum (fun j _ => Nat.zero_le (ε j)) (mem_univ i)).trans h)

/-- Minimize (3) by finite attainment. Surplus mismatch credits can be dropped
and row-private work can be taken to be the exact remaining distance. -/
theorem optimal_labels (T : Rooted E) (p : I → Finset E) (s D : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i) :
    ∃ (d : Finset E → ℕ) (g ε : I → ℕ), T.Labels d ∧ (T.zeroCenters d).card ≤ s ∧
      (∑ i, ε i) ≤ D ∧ (∀ i, g i + ε i = d (p i)) ∧
      ∀ C' : Finset (Finset E), ∀ g' ε' : I → ℕ,
        Covers T p (fun i => g' i + ε' i) C' → C'.card ≤ s → (∑ i, ε' i) ≤ D →
        budgetCost a b w (T.zeroCenters d).card ((T.zeroCenters d).biUnion id).card g ≤
          budgetCost a b w C'.card (C'.biUnion id).card g' := by
  classical
  obtain ⟨A, hA⟩ := allocations I D
  let valid (C : Finset (Finset E)) := (∀ c ∈ C, T.Vertex c ∧ c ≠ ∅) ∧ C.card ≤ s
  let choices := (Finset.univ.filter valid) ×ˢ A
  let cost (x : Finset (Finset E) × (I → ℕ)) :=
    budgetCost a b w x.1.card (x.1.biUnion id).card (fun i => nearestGap x.1 (p i) - x.2 i)
  have hne : choices.Nonempty := by
    exact ⟨(∅, 0), mem_product.mpr ⟨by simp [valid], (hA _).mpr (by simp)⟩⟩
  obtain ⟨⟨C, ε⟩, hc, hmin⟩ := choices.exists_min_image cost hne
  obtain ⟨hc, hε⟩ := mem_product.mp hc
  obtain ⟨hv, hs⟩ := (mem_filter.mp hc).2
  have hd := Rooted.labels_nearestGap (T := T) hv
  have hz := Rooted.zeroCenters_nearestGap (T := T) hv
  refine ⟨nearestGap C, fun i => nearestGap C (p i) - ε i,
    fun i => min (ε i) (nearestGap C (p i)), hd, by rwa [hz], ?_, fun i => by dsimp only; omega, ?_⟩
  · exact (Finset.sum_le_sum fun i _ => min_le_left _ _).trans ((hA _).mp hε)
  · intro C' g' ε' hcov hs' hε'
    rw [hz]
    have hc' : (C', ε') ∈ choices :=
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcov.1, hs'⟩, (hA _).mpr hε'⟩
    refine (hmin _ hc').trans (budgetCost_mono ha hb hw le_rfl le_rfl fun i => ?_)
    obtain ⟨c, hmem, hgap⟩ := hcov.2 i
    exact Nat.sub_le_iff_le_add.mpr ((nearestGap_le hmem).trans hgap)

/-- The cost of (3) is attained, agrees with the minimum over arbitrary
two-stage linear circuits, and is realized by a signed circuit. -/
theorem tree_circuit_min (K : Type*) [Field K] [DecidableEq K]
    (hp : ∀ i, T.Vertex (p i)) (s D : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i) :
    ∃ m : W,
      IsLeast {v | ∃ (C : Finset (Finset E)) (g ε : I → ℕ),
        Covers T p (fun i => g i + ε i) C ∧ C.card ≤ s ∧ (∑ i, ε i) ≤ D ∧
        budgetCost a b w C.card (C.biUnion id).card g = v} m ∧
      IsLeast {v | ∃ (k h : ℕ) (g ε : I → ℕ), TwoStage K p k h g ε ∧
        k ≤ s ∧ (∑ i, ε i) ≤ D ∧ budgetCost a b w k h g = v} m ∧
      ∃ (k h : ℕ) (g ε : I → ℕ), SignedTwoStage K T p k h g ε ∧
        k ≤ s ∧ (∑ i, ε i) ≤ D ∧ budgetCost a b w k h g = m := by
  obtain ⟨d, g, ε, hd, hs, hε, heq, hbest⟩ := optimal_labels T p s D ha hb hw
  let C := T.zeroCenters d
  have hcov : Covers T p (fun i => g i + ε i) C :=
    (hd.covers_iff hp _).mpr fun i => (heq i).ge
  have hrun := signedTwoStage_of_centers K hp hcov.1 le_rfl le_rfl hcov.2
  refine ⟨budgetCost a b w C.card (C.biUnion id).card g,
    ⟨⟨C, g, ε, hcov, hs, hε, rfl⟩, ?_⟩,
    ⟨⟨_, _, g, ε, hrun.toTwoStage, hs, hε, rfl⟩, ?_⟩,
    ⟨_, _, g, ε, hrun, hs, hε, rfl⟩⟩
  · rintro _ ⟨C', g', ε', hcov', hs', hε', rfl⟩
    exact hbest C' g' ε' hcov' hs' hε'
  · rintro _ ⟨k, h, g', ε', hrun', hk, hε', rfl⟩
    obtain ⟨C', hcov', hs', hh'⟩ := hrun'.centers hp
    exact (hbest C' g' ε' hcov' (hs'.trans hk) hε').trans
      (budgetCost_mono ha hb hw hs' hh' fun _ => le_rfl)

end MCCTheory.Tree
