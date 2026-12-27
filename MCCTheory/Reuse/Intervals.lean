module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max

/-!
Interval packing for Proposition 5.1. An occurrence `(u, v)` uses the primitive
positions from `u` through `v` inclusive and covers gaps from `u` up to `v` exclusive.
Two occurrences sharing even one primitive cannot both be used in one parse.
-/

@[expose] public section
namespace MCCTheory.Reuse

open Finset

/-- A collection of occurrences disjoint on primitive positions. -/
def Packing (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.2 < b.1 ∨ b.2 < a.1

instance (P : Finset (ℕ × ℕ)) : Decidable (Packing P) := by
  unfold Packing
  infer_instance

/-- The gaps between consecutive primitives covered by at least one occurrence. -/
def gaps (S : Finset (ℕ × ℕ)) : Finset ℕ := S.biUnion fun a => Ico a.1 a.2

/-- The savings from replacing each occurrence in a packing by a unit call. -/
def saving (P : Finset (ℕ × ℕ)) : ℕ := ∑ a ∈ P, (a.2 - a.1)

/-- Maximum saving over all compatible subcollections. -/
def bestSaving (S : Finset (ℕ × ℕ)) : ℕ :=
  (S.powerset.filter Packing).sup saving

private theorem gaps_mono {S T : Finset (ℕ × ℕ)} (h : S ⊆ T) : gaps S ⊆ gaps T :=
  biUnion_subset_biUnion_of_subset_left _ h

private theorem packing_gap_count {P : Finset (ℕ × ℕ)} (hP : Packing P) :
    (gaps P).card = saving P := by
  unfold gaps
  rw [card_biUnion]
  · simp [saving]
  · intro a ha b hb hne
    change Disjoint (Ico a.1 a.2) (Ico b.1 b.2)
    rw [disjoint_iff_ne]
    intro i hi j hj
    obtain ⟨_, _⟩ := mem_Ico.mp hi
    obtain ⟨_, _⟩ := mem_Ico.mp hj
    rcases hP a ha b hb hne with h | h <;> omega

private theorem pack_insert {P : Finset (ℕ × ℕ)} {a : ℕ × ℕ}
    (hP : Packing P) (hleft : ∀ b ∈ P, a.2 < b.1) : Packing (insert a P) := by
  intro x hx y hy hne
  rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
  · exact (hne rfl).elim
  · exact .inl (hleft _ hy')
  · exact .inr (hleft _ hx')
  · exact hP x hx' y hy' hne

/-- If `a` is leftmost and two other occurrences touch it, the shorter-reaching
one can be removed. The gaps before the end of `a` are covered by `a`. The others
are covered by the farther-reaching occurrence. -/
private theorem drop_middle {S : Finset (ℕ × ℕ)} {a x y : ℕ × ℕ}
    (ha : a ∈ S) (hax : a ≠ x) (hy : y ∈ S) (hyx : y ≠ x)
    (hleft : a.1 ≤ x.1) (htouch : y.1 ≤ a.2) (hright : x.2 ≤ y.2) :
    gaps S ⊆ gaps (S.erase x) := by
  intro i hi
  obtain ⟨z, hz, hzi⟩ := mem_biUnion.mp hi
  by_cases hzx : z = x
  · subst z
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hzi
    rcases lt_or_ge i a.2 with h | h
    · exact mem_biUnion.mpr ⟨a, mem_erase.mpr ⟨hax, ha⟩, mem_Ico.mpr ⟨hleft.trans h₁, h⟩⟩
    · exact mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hyx, hy⟩, mem_Ico.mpr ⟨htouch.trans h, h₂.trans_le hright⟩⟩
  · exact mem_biUnion.mpr ⟨z, mem_erase.mpr ⟨hzx, hz⟩, hzi⟩

private theorem add_left {S P Q : Finset (ℕ × ℕ)} {a : ℕ × ℕ}
    (h : gaps (S.erase a) ⊆ gaps P ∪ gaps Q) :
    gaps S ⊆ gaps (insert a P) ∪ gaps Q := by
  intro i hi
  obtain ⟨z, hz, hzi⟩ := mem_biUnion.mp hi
  by_cases hza : z = a
  · subst z
    exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_insert_self .., hzi⟩)
  · have hmem := h (mem_biUnion.mpr ⟨z, mem_erase.mpr ⟨hza, hz⟩, hzi⟩)
    exact mem_union.mpr ((mem_union.mp hmem).imp
      (fun hp => gaps_mono (subset_insert _ _) hp) id)

/-- All gaps covered by a finite family can be covered by the union of two
packings from that family. Distinct intervals of a single packing cannot touch. -/
theorem two_packing_cover (S : Finset (ℕ × ℕ)) :
    ∃ P ⊆ S, ∃ Q ⊆ S, Packing P ∧ Packing Q ∧ Disjoint P Q ∧
      gaps S ⊆ gaps P ∪ gaps Q := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | hn
    · subst S
      exact ⟨∅, empty_subset _, ∅, empty_subset _, by simp [Packing, gaps]⟩
    obtain ⟨a, ha, hleft⟩ := S.exists_min_image Prod.fst hn
    obtain ⟨P, hp, Q, hq, hP, hQ, hd, hc⟩ := ih _ (erase_ssubset ha)
    have hp' := hp.trans (erase_subset _ _)
    have hq' := hq.trans (erase_subset _ _)
    by_cases h₁ : ∀ x ∈ P, a.2 < x.1
    · exact ⟨insert a P, insert_subset_iff.mpr ⟨ha, hp'⟩, Q, hq',
        pack_insert hP h₁, hQ, disjoint_insert_left.mpr
          ⟨fun h => notMem_erase _ _ (hq h), hd⟩, add_left hc⟩
    by_cases h₂ : ∀ y ∈ Q, a.2 < y.1
    · rw [union_comm] at hc
      exact ⟨insert a Q, insert_subset_iff.mpr ⟨ha, hq'⟩, P, hp',
        pack_insert hQ h₂, hP, disjoint_insert_left.mpr
          ⟨fun h => notMem_erase _ _ (hp h), hd.symm⟩, add_left hc⟩
    push Not at h₁ h₂
    obtain ⟨x, hx, htx⟩ := h₁
    obtain ⟨y, hy, hty⟩ := h₂
    have hxy := disjoint_iff_ne.mp hd x hx y hy
    have reduce (z : ℕ × ℕ) (hz : z ∈ S) (hz' : gaps S ⊆ gaps (S.erase z)) :
        ∃ P ⊆ S, ∃ Q ⊆ S, Packing P ∧ Packing Q ∧ Disjoint P Q ∧
          gaps S ⊆ gaps P ∪ gaps Q := by
      obtain ⟨U, hu, V, hv, hU, hV, hUV, hg⟩ := ih _ (erase_ssubset hz)
      exact ⟨U, hu.trans (erase_subset _ _), V, hv.trans (erase_subset _ _),
        hU, hV, hUV, hz'.trans hg⟩
    rcases le_total x.2 y.2 with h | h
    · exact reduce x (hp' hx) (drop_middle ha (mem_erase.mp (hp hx)).1.symm
        (hq' hy) hxy.symm (hleft x (hp' hx)) hty h)
    · exact reduce y (hq' hy) (drop_middle ha (mem_erase.mp (hq hy)).1.symm
        (hp' hx) hxy (hleft y (hq' hy)) htx h)

/-- Proposition 5.1 on a single trace, with the lower bound multiplied by two. -/
theorem interval_saving_bounds (S : Finset (ℕ × ℕ)) :
    bestSaving S ≤ (gaps S).card ∧ (gaps S).card ≤ 2 * bestSaving S := by
  constructor
  · apply Finset.sup_le
    intro P h
    obtain ⟨hp, hP⟩ := mem_filter.mp h
    rw [← packing_gap_count hP]
    exact card_le_card (gaps_mono (mem_powerset.mp hp))
  · obtain ⟨P, hp, Q, hq, hP, hQ, _, hc⟩ := two_packing_cover S
    have h := (card_le_card hc).trans (card_union_le _ _)
    rw [packing_gap_count hP, packing_gap_count hQ] at h
    rw [Nat.two_mul]
    exact h.trans (Nat.add_le_add (le_sup (mem_filter.mpr ⟨mem_powerset.mpr hp, hP⟩))
      (le_sup (mem_filter.mpr ⟨mem_powerset.mpr hq, hQ⟩)))

/-- Both constants are attained. The adjacent pairs in a three-symbol trace
share their middle primitive, whereas a single pair realizes all covered gaps. -/
theorem interval_saving_sharp :
    bestSaving {(0, 1), (1, 2)} = 1 ∧ (gaps {(0, 1), (1, 2)}).card = 2 ∧
    bestSaving {(0, 1)} = 1 ∧ (gaps {(0, 1)}).card = 1 := by
  decide

end MCCTheory.Reuse
