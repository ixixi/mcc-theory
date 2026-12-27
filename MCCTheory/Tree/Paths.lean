module

public import MCCTheory.Tree.Metric

/-! Prefix geometry for a rooted tree. -/

@[expose] public section
namespace MCCTheory.Tree
variable {E : Type*} [DecidableEq E] {T : Rooted E}
variable {p q a : Finset E} {e : E}

/-- A path through an edge contains the full prefix ending there. -/
theorem Rooted.tip_subset (hp : T.Vertex p) (he : e ∈ p) : T.tip e ⊆ p := by
  revert he
  apply Rooted.vertex_induction (T := T) (p := p) _ _ hp
  · simp
  · intro d ih h
    rcases Finset.mem_insert.mp h with rfl | hd
    · exact Finset.Subset.refl _
    · exact (ih hd).trans (Finset.subset_insert ..)

/-- A strict prefix of a path omits its last edge. -/
theorem Rooted.strict_prefix (hp : T.Vertex p) (hs : p ⊂ T.tip e) : p ⊆ T.before e := by
  intro d hd
  exact (Finset.mem_insert.mp (hs.1 hd)).resolve_left fun h =>
    hs.2 (Rooted.tip_subset hp (h ▸ hd))

/-- Two prefixes of the same vertex are comparable. -/
theorem Rooted.comparable (hp : T.Vertex p) (hq : T.Vertex q) (ha : T.Vertex a)
    (hpa : p ⊆ a) (hqa : q ⊆ a) : p ⊆ q ∨ q ⊆ p := by
  revert hpa hqa
  apply Rooted.vertex_induction (T := T) (p := a) _ _ ha
  · intro h _
    exact Or.inl (h.trans (Finset.empty_subset _))
  · intro d ih h₁ h₂
    by_cases h : T.tip d ⊆ p
    · exact Or.inr (h₂.trans h)
    by_cases h' : T.tip d ⊆ q
    · exact Or.inl (h₁.trans h')
    exact ih (Rooted.strict_prefix hp ⟨h₁, h⟩) (Rooted.strict_prefix hq ⟨h₂, h'⟩)

/-- Every prefix length up to the depth occurs on a root path. -/
theorem Rooted.prefix_of_card (hp : T.Vertex p) (n : ℕ) (hn : n ≤ p.card) :
    ∃ a, T.Vertex a ∧ a ⊆ p ∧ a.card = n := by
  revert hn
  apply Rooted.vertex_induction (T := T) (p := p) _ _ hp
  · intro h
    exact ⟨∅, .inl rfl, Finset.Subset.refl _, h.antisymm (by simp) |>.symm⟩
  · intro d ih h
    rcases h.eq_or_lt with he | hl
    · exact ⟨T.tip d, .inr ⟨d, rfl⟩, Finset.Subset.refl _, he.symm⟩
    · rw [Rooted.tip, Finset.card_insert_of_notMem (T.fresh d)] at hl
      obtain ⟨a, ha, hs, he⟩ := ih (by omega)
      exact ⟨a, ha, hs.trans (Finset.subset_insert ..), he⟩

/-- Once the two paths split, an edge below the split only occurs on its branch. -/
theorem Rooted.below (ha : T.Vertex a) (hp : T.Vertex p) (hs : a ⊆ p)
    (he : e ∈ p \ a) : a ⊂ T.tip e := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp he
  have hne : ¬T.tip e ⊆ a := fun h => h₂ (h (Finset.mem_insert_self ..))
  exact ⟨(Rooted.comparable ha (.inr ⟨e, rfl⟩) hp hs (Rooted.tip_subset hp h₁)).resolve_right hne,
    hne⟩

private theorem gap_eq (p q : Finset E) :
    gap p q + 2 * (p ∩ q).card = p.card + q.card := by
  have h := Finset.card_sdiff_add_card_inter p q
  have h' := Finset.card_sdiff_add_card_inter q p
  rw [Finset.inter_comm] at h'
  unfold gap
  omega

/-- The top of a deepest remaining ball hits all remaining balls meeting it. -/
theorem Rooted.top_hits (hp : T.Vertex p) (hq : T.Vertex q) (ha : T.Vertex a)
    {r s : ℕ} (hsub : a ⊆ p) (hsize : a.card + r = p.card)
    (hdeep : q.card ≤ a.card + s) (hne : gap p q ≤ r + s) : gap a q ≤ s := by
  by_cases h : a ⊆ q
  · have := gap_of_subset h
    omega
  have hi : p ∩ q ⊆ a ∩ q := by
    intro d hd
    obtain ⟨hp', hq'⟩ := Finset.mem_inter.mp hd
    refine Finset.mem_inter.mpr ⟨?_, hq'⟩
    by_contra hn
    have hu := Rooted.below ha hp hsub (Finset.mem_sdiff.mpr ⟨hp', hn⟩)
    exact h (hu.1.trans (Rooted.tip_subset hq hq'))
  have := Finset.card_le_card hi
  have := gap_eq p q
  have := gap_eq a q
  omega

end MCCTheory.Tree
