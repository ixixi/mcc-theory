module

public import MCCTheory.Tree.DPShape

/-!
The shared-edge charge in the recurrence equals the cardinality of the
union of root paths, even when several centers share an initial segment.
-/

@[expose] public section
namespace MCCTheory.Tree.DP
open Finset

variable {E W : Type*} [DecidableEq E]
variable {T : Rooted E} {t u : Branch (Finset E)}

private structure Embedded (T : Rooted E) (t : Branch (Finset E)) : Prop where
  simple : t.Simple
  nodes : ∀ x ∈ t.nodes, T.Vertex x
  edges : ∀ x y, (x,y) ∈ t.edges → ∃ e, x = T.before e ∧ y = T.tip e

private theorem split (h : Embedded T (t.graft u)) :
    Embedded T t ∧ Embedded T u ∧ Disjoint t.nodes u.nodes ∧
    ∃ e, t.top = T.before e ∧ u.top = T.tip e := by
  obtain ⟨ht, hu, hd⟩ := h.simple
  exact ⟨⟨ht, fun x hx => h.nodes x (mem_union_left _ hx),
    fun x y hxy => h.edges x y (mem_insert_of_mem (mem_union_left _ hxy))⟩,
    ⟨hu, fun x hx => h.nodes x (mem_union_right _ hx),
    fun x y hxy => h.edges x y (mem_insert_of_mem (mem_union_right _ hxy))⟩,
    hd, h.edges _ _ (mem_insert_self ..)⟩

/-- Every edge of a vertex below the branch root has its tip in that branch. -/
private theorem paths (h : Embedded T t) {x : Finset E} (hx : x ∈ t.nodes) :
    t.top ⊆ x ∧ ∀ e ∈ x, e ∉ t.top → T.tip e ∈ t.nodes := by
  induction t with
  | one v =>
    obtain rfl : x = v := mem_singleton.mp hx
    exact ⟨Subset.refl _, fun _ he hn => (hn he).elim⟩
  | graft t u ih₁ ih₂ =>
    obtain ⟨ht, hu, _, d, h₁, h₂⟩ := split h
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hs, he⟩ := ih₁ ht hx
      exact ⟨hs, fun e hmem hn => mem_union_left _ (he e hmem hn)⟩
    · obtain ⟨hs, he⟩ := ih₂ hu hx
      have hsub : t.top ⊆ u.top := by rw [h₁, h₂]; exact subset_insert ..
      refine ⟨hsub.trans hs, fun e hmem hn => mem_union_right _ ?_⟩
      by_cases hem : e ∈ u.top
      · rw [h₂, Rooted.tip, mem_insert] at hem
        have hed : e = d := hem.resolve_right fun h' => hn (h₁.symm ▸ h')
        rw [hed, ← h₂]
        exact u.top_mem
      · exact he e hmem hem

private def zeros (t : Branch (Finset E)) (f : Finset E → Offer W) :=
  t.nodes.filter fun x => x ≠ ∅ ∧ (f x).label = 0

private def used (t : Branch (Finset E)) (f : Finset E → Offer W) :=
  (zeros t f).biUnion fun x => x \ t.top

private theorem used_graft (h : Embedded T (t.graft u)) (f : Finset E → Offer W) :
    (used (t.graft u) f).card = (used t f).card + (used u f).card +
      if 0 < (zeros u f).card then 1 else 0 := by
  obtain ⟨ht, hu, hd, e, h₁, h₂⟩ := split h
  let extra := (zeros u f).biUnion fun x => x \ t.top
  have heq : used (t.graft u) f = used t f ∪ extra := by
    simp only [used, zeros, Branch.nodes, filter_union, union_biUnion, Branch.top, extra]
  have hdis : Disjoint (used t f) extra := by
    apply disjoint_left.mpr
    intro d hdt hdu
    obtain ⟨x, hxt, hx⟩ := mem_biUnion.mp hdt
    obtain ⟨y, hyu, hy⟩ := mem_biUnion.mp hdu
    obtain ⟨hdx, hdn⟩ := mem_sdiff.mp hx
    obtain ⟨hdy, _⟩ := mem_sdiff.mp hy
    have htip := (paths ht (mem_filter.mp hxt).1).2 d hdx hdn
    apply disjoint_left.mp hd htip
    by_cases he : d = e
    · rw [he, ← h₂]
      exact u.top_mem
    · apply (paths hu (mem_filter.mp hyu).1).2 d hdy
      rw [h₂, Rooted.tip, mem_insert, ← h₁]
      exact not_or.mpr ⟨he, hdn⟩
  rw [heq, card_union_of_disjoint hdis, Nat.add_assoc]
  congr 1
  split
  next hpos =>
    have haux : extra = insert e (used u f) := by
      ext d
      rw [mem_insert]
      by_cases hde : d = e
      · subst d
        obtain ⟨y, hy⟩ := card_pos.mp hpos
        have he : e ∈ u.top := h₂.symm ▸ mem_insert_self ..
        exact iff_of_true (mem_biUnion.mpr ⟨y, hy, mem_sdiff.mpr
          ⟨(paths hu (mem_filter.mp hy).1).1 he, h₁.symm ▸ T.fresh e⟩⟩) (.inl rfl)
      · simp [extra, used, h₁, h₂, Rooted.tip, hde]
    rw [haux, card_insert_of_notMem]
    simp [used, h₂, Rooted.tip]
  next hn =>
    have hz := card_eq_zero.mp (Nat.eq_zero_of_not_pos hn)
    simp [extra, used, hz]

variable [CommSemiring W]

private theorem eval_cost (M : Model (Finset E) W) (f : Finset E → Offer W)
    (h : Embedded T t) (p : Option ℕ) (hp : p = none ↔ t.top = ∅) :
    (M.eval f t p).1.count = (zeros t f).card ∧
    (M.eval f t p).1.credits = (∑ x ∈ t.nodes, (f x).credits) ∧
    (M.eval f t p).2 = M.slot * ((zeros t f).card : W) +
      M.edge * ((used t f).card : W) + ∑ x ∈ t.nodes, (f x).price := by
  induction t generalizing p with
  | one x =>
    have he : p.isSome ↔ x ≠ ∅ := by
      rw [Option.isSome_iff_ne_none]
      exact not_congr hp
    have hu : used (.one x) f = ∅ := by
      ext e
      simp [used, zeros, Branch.nodes, Branch.top]
    rw [hu]
    simp only [Model.eval, Model.start, zeros, Branch.nodes, he, filter_singleton]
    split <;> simp [add_comm]
  | graft t u ih₁ ih₂ =>
    obtain ⟨ht, hu, hd, e, _, h₂⟩ := split h
    have hne : u.top ≠ ∅ := by rw [h₂]; exact (insert_nonempty ..).ne_empty
    obtain ⟨hk, he, hc⟩ := ih₁ ht p hp
    obtain ⟨hk', he', hc'⟩ := ih₂ hu (some (f t.top).label) (by simp [hne])
    have hz : (zeros (t.graft u) f).card = (zeros t f).card + (zeros u f).card := by
      simp only [zeros, Branch.nodes, filter_union]
      exact card_union_of_disjoint (Disjoint.mono (filter_subset ..) (filter_subset ..) hd)
    rw [Model.eval, hz, used_graft h, Branch.nodes, sum_union hd, sum_union hd]
    simp only [Model.merge, hk, hk', he, he', hc, hc', true_and]
    by_cases hpos : 0 < (zeros u f).card <;>
      simp [hpos, Nat.cast_add, mul_add] <;> ac_rfl

/-- At the root all local credits and prices add. The edge price is charged
on the union of the zero vertices' paths, once per distinct active edge. -/
theorem Represents.eval_cost [Fintype E] (h : Represents T t)
    (M : Model (Finset E) W) (f : Finset E → Offer W) :
    let C := T.zeroCenters (fun x => (f x).label)
    (M.eval f t none).1.count = C.card ∧
    (M.eval f t none).1.credits = (∑ x ∈ t.nodes, (f x).credits) ∧
    (M.eval f t none).2 = M.slot * (C.card : W) +
      M.edge * ((C.biUnion id).card : W) + ∑ x ∈ t.nodes, (f x).price := by
  intro C
  have hz : zeros t f = C := by
    ext x
    simp [zeros, C, h.nodes, Rooted.mem_zeroCenters]
  have hu : used t f = C.biUnion id := by simp [used, hz, h.root]; rfl
  have hem : Embedded T t := ⟨h.simple, fun x hx => (h.nodes x).mp hx,
    fun x y he => (h.edges x y).mp he⟩
  simpa only [hz, hu] using DP.eval_cost M f hem none (iff_of_true rfl h.root)

end MCCTheory.Tree.DP
