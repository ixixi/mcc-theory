module

public import MCCTheory.Circuit.Projection
public import MCCTheory.Tree.Recognition

/-! The conflict graph and the bounded search for a laminar core. -/

@[expose] public section
namespace MCCTheory.Circuit
open Finset MCCTheory.Tree
variable {I E : Type*} [DecidableEq E] [Fintype E] {p : I → Finset E}

/-- Intersecting, incomparable column supports give an edge. -/
def Conflict (p : I → Finset E) (e f : E) : Prop :=
  (column p e ∩ column p f).Nonempty ∧ ¬ column p e ⊆ column p f ∧ ¬ column p f ⊆ column p e

private theorem retained_column {D : Finset E} (e : {e // e ∉ D}) :
    column (deleteColumns p D) e = column p e.val := by
  ext i
  exact mem_deleteColumns

/-- The cover condition includes all and only the required deletions. -/
theorem laminar_iff_conflict_cover (p : I → Finset E) (D : Finset E) :
    Laminar (deleteColumns p D) ↔ ∀ e f, Conflict p e f → e ∈ D ∨ f ∈ D := by
  unfold Laminar
  simp only [retained_column]
  constructor
  · intro h e f hconf
    by_contra! hmiss
    exact (h ⟨e, hmiss.1⟩ ⟨f, hmiss.2⟩ hconf.1).elim hconf.2.1 hconf.2.2
  · intro h e f hi
    by_contra! hc
    exact (h e.val f.val ⟨hi, hc⟩).elim e.property f.property

namespace Deletion

/-- Can the current deletions be completed with at most `q` extra columns? -/
def Feasible (p : I → Finset E) (S : Finset E) (q : ℕ) : Prop :=
  ∃ D, S ⊆ D ∧ D.card ≤ S.card + q ∧ Laminar (deleteColumns p D)

private theorem branch {S : Finset E} {e f : E} (h : Conflict p e f)
    (he : e ∉ S) (hf : f ∉ S) (q : ℕ) :
    Feasible p S (q + 1) ↔ Feasible p (insert e S) q ∨ Feasible p (insert f S) q := by
  constructor
  · rintro ⟨D, hs, hc, hl⟩
    rcases (laminar_iff_conflict_cover p D).mp hl e f h with hd | hd
    · left
      exact ⟨D, insert_subset hd hs, by rw [card_insert_of_notMem he]; omega, hl⟩
    · right
      exact ⟨D, insert_subset hd hs, by rw [card_insert_of_notMem hf]; omega, hl⟩
  · rintro (⟨D, hs, hc, hl⟩ | ⟨D, hs, hc, hl⟩)
    · rw [card_insert_of_notMem he] at hc
      exact ⟨D, (subset_insert ..).trans hs, by omega, hl⟩
    · rw [card_insert_of_notMem hf] at hc
      exact ⟨D, (subset_insert ..).trans hs, by omega, hl⟩

variable {L : List (E × E)}

/-- A list of all ordered conflicting pairs, supplied in any order. -/
def Edges (p : I → Finset E) (L : List (E × E)) : Prop :=
  ∀ e f, (e, f) ∈ L ↔ Conflict p e f

def uncovered (L : List (E × E)) (S : Finset E) : Option (E × E) :=
  L.find? fun z => decide (z.1 ∉ S ∧ z.2 ∉ S)

private theorem finished (hl : Edges p L) (S : Finset E) :
    uncovered L S = none ↔ Laminar (deleteColumns p S) := by
  rw [uncovered, List.find?_eq_none, laminar_iff_conflict_cover]
  constructor
  · intro h e f hc
    by_contra! hm
    exact h (e, f) ((hl e f).mpr hc) (decide_eq_true hm)
  · rintro h ⟨e, f⟩ hm ht
    exact (h e f ((hl e f).mp hm)).elim (of_decide_eq_true ht).1 (of_decide_eq_true ht).2

/-- Test whether the budget suffices, also counting the visited nodes.
Both child nodes are counted even if the first already succeeds. -/
def search (L : List (E × E)) (S : Finset E) : ℕ → Bool × ℕ
  | 0 => ((uncovered L S).isNone, 1)
  | q + 1 =>
    match uncovered L S with
    | none => (true, 1)
    | some (e, f) =>
      let a := search L (insert e S) q
      let b := search L (insert f S) q
      (a.1 || b.1, 1 + a.2 + b.2)

/-- Correctness and node count of the bounded search on the conflict graph. -/
theorem search_spec (hl : Edges p L) (S : Finset E) (q : ℕ) :
    ((search L S q).1 = true ↔ Feasible p S q) ∧
      (search L S q).2 + 1 ≤ 2 ^ (q + 1) := by
  induction q generalizing S with
  | zero =>
    rw [search]
    refine ⟨?_, le_rfl⟩
    simp only [Option.isNone_iff_eq_none, finished hl]
    constructor
    · exact fun hs => ⟨S, Subset.rfl, le_rfl, hs⟩
    · rintro ⟨D, hs, hc, ht⟩
      rwa [eq_of_subset_of_card_le hs hc]
  | succ q ih =>
    rw [search]
    cases hu : uncovered L S with
    | none =>
      exact ⟨⟨fun _ => ⟨S, Subset.rfl, Nat.le_add_right _ _, (finished hl S).mp hu⟩,
        fun _ => rfl⟩, by rw [pow_succ]; have := Nat.two_pow_pos (q + 1); dsimp; omega⟩
    | some z =>
      obtain ⟨e, f⟩ := z
      have hc := (hl e f).mp (List.mem_of_find?_eq_some hu)
      have ht := List.find?_some hu
      have hm : e ∉ S ∧ f ∉ S := of_decide_eq_true ht
      obtain ⟨ha, hca⟩ := ih (insert e S)
      obtain ⟨hb, hcb⟩ := ih (insert f S)
      constructor
      · simp only [Bool.or_eq_true, ha, hb, branch hc hm.1 hm.2 q]
      · rw [pow_succ]
        dsimp
        omega

theorem search_root (hl : Edges p L) (q : ℕ) :
    ((search L ∅ q).1 = true ↔ ∃ D : Finset E, D.card ≤ q ∧ Laminar (deleteColumns p D)) ∧
      (search L ∅ q).2 + 1 ≤ 2 ^ (q + 1) := by
  simpa [Feasible] using search_spec hl ∅ q

variable [Fintype I]

/-- Three row tests detect an intersection and both set differences. -/
def crosses (p : I → Finset E) (e f : E) : Bool :=
  decide ((∃ i, e ∈ p i ∧ f ∈ p i) ∧
    (∃ i, e ∈ p i ∧ f ∉ p i) ∧ (∃ i, f ∈ p i ∧ e ∉ p i))

omit [Fintype E] in
theorem crosses_iff (p : I → Finset E) (e f : E) : crosses p e f = true ↔ Conflict p e f := by
  simp [crosses, Conflict, column, Set.Nonempty, Set.subset_def]

/-- Scan pairs of columns in the supplied order. -/
def edgeList (p : I → Finset E) (cols : List E) : List (E × E) :=
  (cols.product cols).filter fun z => crosses p z.1 z.2

omit [Fintype E] in
theorem edgeList_spec (p : I → Finset E) (cols : List E) (hall : ∀ e, e ∈ cols) :
    Edges p (edgeList p cols) := by
  intro e f
  simp [edgeList, hall, crosses_iff]

/-- With a complete list of column labels, the test starts from the matrix.
The bound counts branching nodes and leaves, excluding scans within a node. -/
theorem matrix_search (p : I → Finset E) (cols : List E) (hall : ∀ e, e ∈ cols) (q : ℕ) :
    let r := search (edgeList p cols) ∅ q
    (r.1 = true ↔ ∃ D : Finset E, D.card ≤ q ∧ Laminar (deleteColumns p D)) ∧
      r.2 + 1 ≤ 2 ^ (q + 1) :=
  search_root (edgeList_spec p cols hall) q

end Deletion
end MCCTheory.Circuit
