module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs

/-! A cut argument for the separated balls in Lemma 3.2. -/

@[expose] public section
namespace MCCTheory.Tree

variable {V E K : Type*} [DecidableEq V] [Ring K]

/-- Net flow into a set of vertices, with each edge oriented from `src` to `dst`. -/
def cutSum (edges : Finset E) (src dst : E → V) (B : Finset V) (f : E → K) : K :=
  ∑ e ∈ edges, ((if dst e ∈ B then 1 else 0) - (if src e ∈ B then 1 else 0)) * f e

/-- A nonzero cut sum forces a crossing edge in the support of the flow.
The implication works for every orientation and also in characteristic two. -/
theorem exists_crossing_of_cut_ne_zero {edges : Finset E} {src dst : E → V}
    {B : Finset V} {f : E → K} (h : cutSum edges src dst B f ≠ 0) :
    ∃ e ∈ edges, f e ≠ 0 ∧
      ((src e ∈ B ∧ dst e ∉ B) ∨ (src e ∉ B ∧ dst e ∈ B)) := by
  by_contra hn
  apply h
  unfold cutSum
  apply Finset.sum_eq_zero
  intro e he
  by_cases hf : f e = 0
  · simp [hf]
  by_cases hs : src e ∈ B <;> by_cases hd : dst e ∈ B
  · simp [hs, hd]
  · exact (hn ⟨e, he, hf, .inl ⟨hs, hd⟩⟩).elim
  · exact (hn ⟨e, he, hf, .inr ⟨hs, hd⟩⟩).elim
  · simp [hs, hd]

end MCCTheory.Tree
