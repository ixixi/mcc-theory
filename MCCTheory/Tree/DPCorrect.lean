module

public import MCCTheory.Tree.DPCost

/-!
Correctness of the dynamic program given local cost tables, as in Section 4.
Each vertex table contains achievable prices and a cheapest price for every
feasible exact local error count. No global optimality premise is used.
-/

@[expose] public section
namespace MCCTheory.Tree.DP
open Finset

variable {E I W : Type*} [DecidableEq E] [Fintype I]
variable [CommSemiring W] [LinearOrder W] [IsStrictOrderedRing W]

/-- The specification of a local table refers only to rows ending at `x`. -/
structure LocalTables (M : Model (Finset E) W) (T : Rooted E) (p : I → Finset E)
    (w : I → W) : Prop where
  sound : ∀ x, T.Vertex x → ∀ z ∈ M.offers x, ∃ g ε : I → ℕ,
    (∀ i, p i = x → g i + ε i = z.label) ∧
    z.credits = (∑ i with p i = x, ε i) ∧ z.price = (∑ i with p i = x, w i * (g i : W))
  complete : ∀ x, T.Vertex x → ∀ d ≤ M.H, ∀ g ε : I → ℕ,
    (∀ i, p i = x → g i + ε i = d) → (∑ i with p i = x, ε i) ≤ M.D →
    ∃ c, ⟨d, ∑ i with p i = x, ε i, c⟩ ∈ M.offers x ∧
      c ≤ ∑ i with p i = x, w i * (g i : W)

variable {T : Rooted E} {t : Branch (Finset E)} {p : I → Finset E}
variable {M : Model (Finset E) W} {w : I → W} [Fintype E]

omit [IsStrictOrderedRing W] in
/-- Every root table entry reconstructs a feasible allocation of the same
price, including all the vertex rows even when terminals repeat. -/
theorem root_sound (ht : Represents T t) (hp : ∀ i, T.Vertex (p i))
    (hM : LocalTables M T p w) {z : Entry W} (hz : z ∈ M.table t none) :
    ∃ (C : Finset (Finset E)) (g ε : I → ℕ),
      Covers T p (fun i => g i + ε i) C ∧ C.card ≤ M.s ∧ (∑ i, ε i) ≤ M.D ∧
      budgetCost M.slot M.edge w C.card (C.biUnion id).card g = z.2 := by
  obtain ⟨f, hf⟩ := Model.table_sound ht.simple hz
  obtain ⟨hd, hlo, ⟨_, hs, hD⟩, rfl⟩ := (ht.run_root_iff M f z).mp hf
  obtain ⟨hs', hD', hc⟩ := ht.eval_cost M f
  have hloc (x : Finset E) : ∃ g ε : I → ℕ, T.Vertex x →
      (∀ i, p i = x → g i + ε i = (f x).label) ∧
      (f x).credits = (∑ i with p i = x, ε i) ∧
      (f x).price = (∑ i with p i = x, w i * (g i : W)) := by
    by_cases hv : T.Vertex x
    · obtain ⟨g, ε, h⟩ := hM.sound x hv _ (hlo x hv).1
      exact ⟨g, ε, fun _ => h⟩
    · exact ⟨0, 0, fun h => (hv h).elim⟩
  choose G F hl using hloc
  let g := fun i => G (p i) i
  let ε := fun i => F (p i) i
  have hmap : ∀ i ∈ (univ : Finset I), p i ∈ t.nodes :=
    fun i _ => (ht.nodes _).mpr (hp i)
  refine ⟨T.zeroCenters (fun x => (f x).label), g, ε, (hd.covers_iff hp _).mpr ?_,
    hs'.ge.trans hs, ?_, ?_⟩
  · exact fun i => ((hl _ (hp i)).1 i rfl).ge
  · refine le_trans (le_of_eq ?_) (hD'.ge.trans hD)
    rw [← sum_fiberwise_of_maps_to hmap ε]
    refine sum_congr rfl fun x hx => ?_
    rw [(hl x ((ht.nodes x).mp hx)).2.1]
    exact sum_congr rfl fun i hi => by simp only [ε, (mem_filter.mp hi).2]
  · rw [hc, budgetCost]
    congr 1
    rw [← sum_fiberwise_of_maps_to hmap (fun i => w i * (g i : W))]
    refine sum_congr rfl fun x hx => ?_
    rw [(hl x ((ht.nodes x).mp hx)).2.2]
    exact sum_congr rfl fun i hi => by simp only [g, (mem_filter.mp hi).2]

/-- For an exact distance allocation, replacing each vertex's local choices
by a minimum-price option preserves both resource totals. -/
theorem root_complete (ht : Represents T t) (hp : ∀ i, T.Vertex (p i))
    (hM : LocalTables M T p w) (hH : ∀ x, T.Vertex x → x.card ≤ M.H)
    {d : Finset E → ℕ} {g ε : I → ℕ} (hd : T.Labels d)
    (hs : (T.zeroCenters d).card ≤ M.s) (hD : (∑ i, ε i) ≤ M.D)
    (heq : ∀ i, g i + ε i = d (p i)) :
    ∃ z ∈ M.table t none,
      z.2 ≤ budgetCost M.slot M.edge w (T.zeroCenters d).card
        ((T.zeroCenters d).biUnion id).card g := by
  let e := fun x => ∑ i with p i = x, ε i
  have hloc (x : Finset E) : ∃ c, T.Vertex x →
      ⟨d x, e x, c⟩ ∈ M.offers x ∧ c ≤ ∑ i with p i = x, w i * (g i : W) := by
    by_cases hx : T.Vertex x
    · obtain ⟨c, hc⟩ := hM.complete x hx (d x) ((hd.le_depth hx).trans (hH x hx))
        g ε (fun i hi => (heq i).trans (congrArg d hi))
        ((sum_le_sum_of_subset (filter_subset _ _)).trans hD)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose price hprice using hloc
  let f : Finset E → Offer W := fun x => ⟨d x, e x, price x⟩
  have hmap : ∀ i ∈ (univ : Finset I), p i ∈ t.nodes :=
    fun i _ => (ht.nodes _).mpr (hp i)
  obtain ⟨hs', hD', hc⟩ := ht.eval_cost M f
  have hr : M.Run f t none (M.eval f t none) := by
    refine (ht.run_root_iff M f _).mpr ⟨hd,
      fun x hx => ⟨(hprice x hx).1, (hd.le_depth hx).trans (hH x hx)⟩,
      ⟨?_, hs'.le.trans hs, ?_⟩, rfl⟩
    · rw [Model.eval_label, ht.root]
      exact hd.root.le.trans (Nat.zero_le _)
    · exact hD'.le.trans ((sum_fiberwise_of_maps_to hmap ε).le.trans hD)
  obtain ⟨z, hz, _, hle⟩ := Model.table_complete hr
  refine ⟨z, hz, hle.trans ?_⟩
  rw [hc, budgetCost]
  refine add_le_add le_rfl ?_
  rw [← sum_fiberwise_of_maps_to hmap (fun i => w i * (g i : W))]
  exact sum_le_sum fun x hx => (hprice x ((ht.nodes x).mp hx)).2

/-- Proposition 4.1, correctness and reconstruction. The root table has
a least-cost entry. Its price minimizes (3) and also the full two-stage
circuit objective, with an attaining signed circuit. -/
theorem optimal_root (K : Type*) [Field K] [DecidableEq K]
    (ht : Represents T t) (hp : ∀ i, T.Vertex (p i))
    (hM : LocalTables M T p w) (hH : ∀ x, T.Vertex x → x.card ≤ M.H)
    (ha : 0 ≤ M.slot) (hb : 0 ≤ M.edge) (hw : ∀ i, 0 ≤ w i) :
    ∃ z ∈ M.table t none, (∀ y ∈ M.table t none, z.2 ≤ y.2) ∧
      IsLeast {v | ∃ (C : Finset (Finset E)) (g ε : I → ℕ),
        Covers T p (fun i => g i + ε i) C ∧ C.card ≤ M.s ∧ (∑ i, ε i) ≤ M.D ∧
        budgetCost M.slot M.edge w C.card (C.biUnion id).card g = v} z.2 ∧
      IsLeast {v | ∃ (k h : ℕ) (g ε : I → ℕ), Circuit.TwoStage K p k h g ε ∧
        k ≤ M.s ∧ (∑ i, ε i) ≤ M.D ∧ budgetCost M.slot M.edge w k h g = v} z.2 ∧
      ∃ (k h : ℕ) (g ε : I → ℕ), Circuit.SignedTwoStage K T p k h g ε ∧
        k ≤ M.s ∧ (∑ i, ε i) ≤ M.D ∧ budgetCost M.slot M.edge w k h g = z.2 := by
  obtain ⟨d, g, ε, hd, hs, hD, heq, hbest⟩ := optimal_labels T p M.s M.D ha hb hw
  obtain ⟨z, hz, hzle⟩ := root_complete ht hp hM hH hd hs hD heq
  obtain ⟨m, htree, hcir, hsigned⟩ := tree_circuit_min K hp M.s M.D ha hb hw
  obtain ⟨C, g', ε', hc, hk, hε, he⟩ := htree.1
  have heq' : z.2 = m := le_antisymm
    (hzle.trans ((hbest C g' ε' hc hk hε).trans he.le))
    (htree.2 (root_sound ht hp hM hz))
  refine ⟨z, hz, ?_⟩
  rw [heq']
  exact ⟨fun _ hy => htree.2 (root_sound ht hp hM hy), htree, hcir, hsigned⟩

end MCCTheory.Tree.DP
