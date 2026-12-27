module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Field.Defs

/-!
The support count used in the necessity direction of Theorem 3.1.
We allow a gate to delete any coordinates of the union of its inputs.
All previous supports remain available, so fanout costs nothing.
-/

@[expose] public section
namespace MCCTheory.Circuit

variable {ι : Type*} [DecidableEq ι]

/-- Supports after a topologically ordered sequence of binary gates.
The empty support and every singleton are available at the start. -/
inductive Available : ℕ → Set (Finset ι) → Prop
  | inputs : Available 0 {s | s.card ≤ 1}
  | gate {n : ℕ} {A : Set (Finset ι)} {x y z : Finset ι}
      (prev : Available n A) (hx : x ∈ A) (hy : y ∈ A) (hz : z ⊆ x ∪ y) :
      Available (n + 1) (insert z A)

section Linear

variable [Fintype ι] {K : Type*} [Field K] [DecidableEq K]

/-- The input coordinates with a nonzero coefficient in a linear form. -/
def supp (f : ι → K) : Finset ι := Finset.univ.filter fun i => f i ≠ 0

/-- Every linear gate is allowed, including gates with cancellation. -/
theorem supp_linear (a b : K) (f g : ι → K) :
    supp (fun i => a * f i + b * g i) ⊆ supp f ∪ supp g := by
  intro i hi
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at *
  by_cases hf : f i = 0
  · exact Or.inr fun hg => hi (by simp [hf, hg])
  · exact Or.inl hf

end Linear

private theorem count_insert (o : ι) (s : Finset ι) (t : Finset (Finset ι)) :
    ((insert s t).filter fun u => o ∉ u).card ≤
      (t.filter fun u => o ∉ u).card + (if o ∈ s then 0 else 1) := by
  by_cases h : o ∈ s
  · simp [Finset.filter_insert, h]
  · simpa [Finset.filter_insert, h] using
      Finset.card_insert_le s (t.filter fun u => o ∉ u)

/-- Replacing one requested output by its two operands adds at most one
request missing the distinguished coordinate. -/
private theorem count_replace (o : ι) {x y z : Finset ι} (hz : z ⊆ x ∪ y)
    (t : Finset (Finset ι)) (ht : z ∉ t) :
    ((insert x (insert y t)).filter fun u => o ∉ u).card ≤
      ((insert z t).filter fun u => o ∉ u).card + 1 := by
  have hx := count_insert o x (insert y t)
  have hy := count_insert o y t
  rw [Finset.filter_insert _ z]
  by_cases h : o ∈ z
  · rw [ite_eq_right (not_not.mpr h)]
    rcases Finset.mem_union.mp (hz h) with h' | h'
    · rw [ite_eq_left h'] at hx
      split at hy <;> omega
    · rw [ite_eq_left h'] at hy
      split at hx <;> omega
  · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp [ht])]
    split at hx <;> split at hy <;> omega

/-- For any collection of output supports, the number of different coordinates
other than `o` is at most the gate count plus the number of supports missing `o`.
In the paper `o` is the common input. Repeated supports need be counted only once. -/
theorem Available.union_bound {n : ℕ} {A : Set (Finset ι)}
    (ha : Available n A) (o : ι) (out : Finset (Finset ι))
    (hout : ∀ s ∈ out, s ∈ A) :
    ((out.biUnion id).erase o).card ≤ n + (out.filter fun s => o ∉ s).card := by
  induction ha generalizing out with
  | inputs =>
    induction out using Finset.induction_on with
    | empty => simp
    | @insert s t hs ih =>
      have h₁ : s.card ≤ 1 := hout s (Finset.mem_insert_self ..)
      have h₂ := ih fun u hu => hout u (Finset.mem_insert_of_mem hu)
      rw [Finset.biUnion_insert, id_eq, Finset.erase_union_distrib, Finset.filter_insert]
      have h₃ := Finset.card_union_le (s.erase o) ((t.biUnion id).erase o)
      by_cases ho : o ∈ s
      · rw [ite_eq_right (not_not.mpr ho)]
        have := Finset.card_erase_add_one ho
        omega
      · rw [ite_eq_left ho, Finset.card_insert_of_notMem (by simp [hs])]
        have := Finset.card_le_card (Finset.erase_subset o s)
        omega
  | @gate n A x y z _ hx hy hz ih =>
    by_cases h : z ∈ out
    · let t := out.erase z
      have ht : z ∉ t := Finset.notMem_erase _ _
      have ha : ∀ s ∈ t, s ∈ A := by
        intro s hs
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hs
        exact (Set.mem_insert_iff.mp (hout s hm)).resolve_left hne
      have hprev := ih (insert x (insert y t)) (by
        intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact hx
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact hy
        exact ha s hs)
      have hsub : (insert z t).biUnion id ⊆ (insert x (insert y t)).biUnion id := by
        simp only [Finset.biUnion_insert, id_eq]
        intro i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · rcases Finset.mem_union.mp (hz hi) with hi | hi <;> simp [hi]
        · simp [hi]
      rw [show out = insert z t from (Finset.insert_erase h).symm]
      have := Finset.card_le_card (Finset.erase_subset_erase o hsub)
      have hcount := count_replace o hz t ht
      omega
    · have hprev := ih out fun s hs =>
        (Set.mem_insert_iff.mp (hout s hs)).resolve_left (by rintro rfl; contradiction)
      omega

/-- A single output of a binary circuit with `n` gates has at most `n+1`
nonzero input coefficients. -/
theorem Available.single_bound {n : ℕ} {A : Set (Finset ι)}
    (ha : Available n A) {s : Finset ι} (hs : s ∈ A) : s.card ≤ n + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · simp
  have h := ha.union_bound o {s} (by simpa using hs)
  have h' : (s.erase o).card ≤ n := by simpa [Finset.filter_singleton, ho] using h
  exact (Finset.card_erase_add_one ho) ▸ Nat.succ_le_succ h'

end MCCTheory.Circuit
