module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
Exact library selection by a frontier of names shared across a task cut.
The local cost function accepts the selected names eligible on a task.
A fallback gives a cost even for the empty assignment. The recurrence
accounts for a one-time price and a unit slot for each selected name.
-/

@[expose] public section
namespace MCCTheory.Grammar.Frontier

open Finset

variable {α ι C : Type*} [DecidableEq α]

/-- All names that can affect at least one task in a list. -/
def names (eligible : ι → Finset α) : List ι → Finset α
  | [] => ∅
  | i :: rest => eligible i ∪ names eligible rest

/-- Names with a decision on the left and a potential use on the right.
The decision survives gaps in the list of eligible tasks. -/
def live (eligible : ι → Finset α) (past future : List ι) : Finset α :=
  names eligible past ∩ names eligible future

/-- The frontier after processing a task and forgetting names at their last use. -/
def advance (eligible : ι → Finset α) (active : Finset α) (i : ι) (rest : List ι) :=
  (active ∪ eligible i) ∩ names eligible rest

/-- Admissible subsets of a given pool under a unit slot budget. -/
def choices (pool : Finset α) (k : ℕ) :=
  pool.powerset.filter fun L => L.card ≤ k

omit [DecidableEq α] in
private theorem choices_nonempty (pool : Finset α) (k : ℕ) :
    (choices pool k).Nonempty := ⟨∅, by simp [choices]⟩

omit [DecidableEq α] in
private theorem mem_choices {pool L : Finset α} {k : ℕ} :
    L ∈ choices pool k ↔ L ⊆ pool ∧ L.card ≤ k := by
  simp [choices]

section Costs

variable (eligible : ι → Finset α) (price : α → C) (cost : ι → Finset α → C)
variable [AddCommMonoid C]

/-- Cost of a single global selection. Repeated tasks pay their local cost
each time, while prices are charged once per selected name. -/
def objective (jobs : List ι) (L : Finset α) : C :=
  (∑ a ∈ L, price a) + (jobs.map fun i => cost i (L ∩ eligible i)).sum

private def remaining (jobs : List ι) (picked X : Finset α) : C :=
  (∑ a ∈ X, price a) + (jobs.map fun i => cost i ((picked ∪ X) ∩ eligible i)).sum

variable [LinearOrder C]

/-- Reference minimum over all feasible global selections. -/
def optimum (jobs : List ι) (k : ℕ) : C :=
  (choices (names eligible jobs) k).inf' (by exact ⟨∅, by simp [choices]⟩) (objective eligible price cost jobs)

/-- Backward recurrence on the remaining tasks. The arguments after the list
are the live names, the selected subset of those names and the remaining slot
budget. Each new decision is made only at its first eligible task. -/
def solve : List ι → Finset α → Finset α → ℕ → C
  | [], _, _, _ => 0
  | i :: rest, active, picked, cap =>
    (choices (eligible i \ active) cap).inf' (by exact ⟨∅, by simp [choices]⟩) fun B =>
      ((∑ a ∈ B, price a) + cost i ((picked ∪ B) ∩ eligible i)) +
        solve rest (advance eligible active i rest)
          ((picked ∪ B) ∩ names eligible rest) (cap - B.card)

omit [LinearOrder C] in
private theorem task_subset {i : ι} {jobs : List ι} (h : i ∈ jobs) :
    eligible i ⊆ names eligible jobs := by
  induction jobs with
  | nil => simp at h
  | cons j rest ih =>
    rw [names]
    rcases List.mem_cons.mp h with rfl | h
    · exact subset_union_left
    · exact (ih h).trans subset_union_right

omit [LinearOrder C] in
private theorem split_cost {i : ι} {rest : List ι} {active picked B Y : Finset α}
    (hB : B ⊆ eligible i \ active)
    (hY : Y ⊆ names eligible rest \ advance eligible active i rest) :
    remaining eligible price cost (i :: rest) picked (B ∪ Y) =
      ((∑ a ∈ B, price a) + cost i ((picked ∪ B) ∩ eligible i)) +
        remaining eligible price cost rest ((picked ∪ B) ∩ names eligible rest) Y := by
  have hnot (a : α) (ha : a ∈ Y) : a ∉ eligible i := by
    obtain ⟨hmem, hno⟩ := mem_sdiff.mp (hY ha)
    exact fun hin => hno (mem_inter.mpr ⟨mem_union_right _ hin, hmem⟩)
  have hd : Disjoint B Y := by
    rw [disjoint_iff_ne]
    rintro a ha _ hy rfl
    exact hnot _ hy (mem_sdiff.mp (hB ha)).1
  have hhead : (picked ∪ (B ∪ Y)) ∩ eligible i = (picked ∪ B) ∩ eligible i := by
    ext a
    simp only [mem_inter, mem_union]
    specialize hnot a
    grind
  have htail : (rest.map fun j => cost j ((picked ∪ (B ∪ Y)) ∩ eligible j)) =
      rest.map fun j => cost j ((((picked ∪ B) ∩ names eligible rest) ∪ Y) ∩ eligible j) := by
    apply List.map_congr_left
    intro j hj
    congr 1
    ext a
    have ha : a ∈ eligible j → a ∈ names eligible rest := fun h => task_subset eligible hj h
    simp only [mem_inter, mem_union]
    grind
  unfold remaining
  rw [sum_union hd, List.map_cons, List.sum_cons, hhead, htail]
  ac_rfl

omit [LinearOrder C] in
private theorem assemble {i : ι} {rest : List ι} {active B Y : Finset α} {cap : ℕ}
    (hB : B ∈ choices (eligible i \ active) cap)
    (hY : Y ∈ choices (names eligible rest \ advance eligible active i rest) (cap - B.card)) :
    B ∪ Y ∈ choices (names eligible (i :: rest) \ active) cap := by
  obtain ⟨hB, hb⟩ := mem_choices.mp hB
  obtain ⟨hY, hy⟩ := mem_choices.mp hY
  refine mem_choices.mpr ⟨?_, (card_union_le ..).trans (by omega)⟩
  intro a ha
  rw [names]
  rcases mem_union.mp ha with ha | ha
  · obtain ⟨hin, hout⟩ := mem_sdiff.mp (hB ha)
    exact mem_sdiff.mpr ⟨mem_union_left _ hin, hout⟩
  · obtain ⟨hin, hout⟩ := mem_sdiff.mp (hY ha)
    exact mem_sdiff.mpr ⟨mem_union_right _ hin,
      fun h => hout (mem_inter.mpr ⟨mem_union_left _ h, hin⟩)⟩

omit [LinearOrder C] in
private theorem decompose {i : ι} {rest : List ι} {active X : Finset α} {cap : ℕ}
    (hX : X ∈ choices (names eligible (i :: rest) \ active) cap) :
    ∃ B ∈ choices (eligible i \ active) cap,
      ∃ Y ∈ choices (names eligible rest \ advance eligible active i rest) (cap - B.card),
        X = B ∪ Y := by
  obtain ⟨hX, hx⟩ := mem_choices.mp hX
  refine ⟨X ∩ eligible i, mem_choices.mpr ⟨?_, (card_le_card inter_subset_left).trans hx⟩,
    X \ eligible i, mem_choices.mpr ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨h, hi⟩ := mem_inter.mp ha
    exact mem_sdiff.mpr ⟨hi, (mem_sdiff.mp (hX h)).2⟩
  · intro a ha
    obtain ⟨h, hi⟩ := mem_sdiff.mp ha
    obtain ⟨hin, hout⟩ := mem_sdiff.mp (hX h)
    rw [names] at hin
    refine mem_sdiff.mpr ⟨(mem_union.mp hin).resolve_left hi, ?_⟩
    exact fun hn => (mem_union.mp (mem_inter.mp hn).1).elim hout hi
  · have := card_inter_add_card_sdiff X (eligible i)
    omega
  · ext a
    simp only [mem_union, mem_inter, mem_sdiff]
    grind

private theorem attained (jobs : List ι) (active picked : Finset α) (cap : ℕ) :
    ∃ X ∈ choices (names eligible jobs \ active) cap,
      remaining eligible price cost jobs picked X =
        solve eligible price cost jobs active picked cap := by
  induction jobs generalizing active picked cap with
  | nil => exact ⟨∅, by simp [choices], by simp [remaining, solve]⟩
  | cons i rest ih =>
    rw [solve]
    obtain ⟨B, hB, heq⟩ := exists_mem_eq_inf' (choices_nonempty (eligible i \ active) cap)
      (fun B => ((∑ a ∈ B, price a) + cost i ((picked ∪ B) ∩ eligible i)) +
        solve eligible price cost rest (advance eligible active i rest)
          ((picked ∪ B) ∩ names eligible rest) (cap - B.card))
    obtain ⟨Y, hY, hy⟩ := ih (advance eligible active i rest)
      ((picked ∪ B) ∩ names eligible rest) (cap - B.card)
    refine ⟨B ∪ Y, assemble eligible hB hY, ?_⟩
    rw [split_cost eligible price cost (mem_choices.mp hB).1 (mem_choices.mp hY).1, hy, heq]

variable [AddLeftMono C]

private theorem lower (jobs : List ι) (active picked : Finset α) (cap : ℕ)
    {X : Finset α} (hX : X ∈ choices (names eligible jobs \ active) cap) :
    solve eligible price cost jobs active picked cap ≤ remaining eligible price cost jobs picked X := by
  induction jobs generalizing active picked cap X with
  | nil =>
    have he : X = ∅ := by simpa [names] using (mem_choices.mp hX).1
    simp [solve, remaining, he]
  | cons i rest ih =>
    obtain ⟨B, hB, Y, hY, rfl⟩ := decompose eligible hX
    rw [solve, split_cost eligible price cost (mem_choices.mp hB).1 (mem_choices.mp hY).1]
    refine (inf'_le _ hB).trans ?_
    exact add_le_add_right (ih _ _ _ hY) _

/-- The initial frontier value is attained by a feasible library and is no
larger than any feasible joint objective. -/
theorem solve_isLeast (jobs : List ι) (k : ℕ) :
    IsLeast {v : C | ∃ L ⊆ names eligible jobs, L.card ≤ k ∧ objective eligible price cost jobs L = v}
      (solve eligible price cost jobs ∅ ∅ k) := by
  constructor
  · obtain ⟨L, hL, he⟩ := attained eligible price cost jobs ∅ ∅ k
    obtain ⟨hsub, hsize⟩ := mem_choices.mp hL
    exact ⟨L, hsub.trans sdiff_subset, hsize, by simpa [remaining, objective] using he⟩
  · rintro _ ⟨L, hL, hsize, rfl⟩
    have hx := lower eligible price cost jobs ∅ ∅ k (X := L)
      (mem_choices.mpr ⟨by simpa using hL, hsize⟩)
    simpa [remaining, objective] using hx

/-- The frontier recurrence and exhaustive library selection give the same optimum. -/
theorem solve_eq_optimum (jobs : List ι) (k : ℕ) :
    solve eligible price cost jobs ∅ ∅ k = optimum eligible price cost jobs k := by
  obtain ⟨⟨L, hsub, hsize, he⟩, hlower⟩ := solve_isLeast eligible price cost jobs k
  apply le_antisymm
  · exact le_inf' _ _ fun X h => hlower
      ⟨X, (mem_choices.mp h).1, (mem_choices.mp h).2, rfl⟩
  · exact (inf'_le _ (mem_choices.mpr ⟨hsub, hsize⟩)).trans_eq he

end Costs

section Width

variable (eligible : ι → Finset α)

private theorem names_append (left right : List ι) :
    names eligible (left ++ right) = names eligible left ∪ names eligible right := by
  induction left with
  | nil => simp [names]
  | cons i left ih => simp [names, ih, union_assoc]

/-- The names currently in scope are precisely those whose interval from
first to last eligible task contains the present task. -/
theorem interval_scope (past : List ι) (i : ι) (rest : List ι) :
    live eligible past (i :: rest) ∪ eligible i =
      names eligible (past ++ [i]) ∩ names eligible (i :: rest) := by
  rw [live, names_append]
  ext a
  simp only [names, mem_union, mem_inter, notMem_empty]
  grind

/-- A name is forgotten only when absent from every later task. -/
theorem advance_live (past : List ι) (i : ι) (rest : List ι) :
    advance eligible (live eligible past (i :: rest)) i rest =
      live eligible (past ++ [i]) rest := by
  rw [advance, interval_scope, live]
  ext a
  simp only [names, mem_union, mem_inter]
  grind

/-- All table keys at a given cut. A key pairs the remaining slot count
with the chosen subset of the live names. -/
def keys (active : Finset α) (k : ℕ) : Finset (ℕ × Finset α) :=
  range (k + 1) ×ˢ active.powerset

/-- Every legal extension of a table key leads to a key at the next cut. -/
theorem transition_key {past rest : List ι} {i : ι} {cap k : ℕ} {picked B : Finset α}
    (hkey : (cap, picked) ∈ keys (live eligible past (i :: rest)) k)
    (hB : B ∈ choices (eligible i \ live eligible past (i :: rest)) cap) :
    (cap - B.card, (picked ∪ B) ∩ names eligible rest) ∈
      keys (live eligible (past ++ [i]) rest) k := by
  rw [← advance_live]
  obtain ⟨hcap, hpick⟩ := mem_product.mp hkey
  refine mem_product.mpr ⟨mem_range.mpr
    ((Nat.sub_le cap B.card).trans_lt (mem_range.mp hcap)), mem_powerset.mpr ?_⟩
  exact inter_subset_inter
    (union_subset_union (mem_powerset.mp hpick) ((mem_choices.mp hB).1.trans sdiff_subset))
    (Finset.Subset.refl _)

omit [DecidableEq α] in
/-- A layer with at most `w` live names has at most `(k+1) 2^w` possible keys. -/
theorem keys_card_le (k : ℕ) {active : Finset α} {w : ℕ} (hw : active.card ≤ w) :
    (keys active k).card ≤ (k + 1) * 2 ^ w := by
  rw [keys, card_product, card_range, card_powerset]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hw)

/-- The same upper bound includes all introductions at the current task.
This counts even assignments rejected for exceeding their remaining budget. -/
theorem transitions_card_le (past : List ι) (i : ι) (rest : List ι) (k : ℕ) {w : ℕ}
    (hw : (names eligible (past ++ [i]) ∩ names eligible (i :: rest)).card ≤ w) :
    ((keys (live eligible past (i :: rest)) k) ×ˢ
      (eligible i \ live eligible past (i :: rest)).powerset).card ≤ (k + 1) * 2 ^ w := by
  rw [← interval_scope] at hw
  rw [card_product, keys, card_product, card_range, card_powerset, card_powerset,
    Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (live eligible past (i :: rest)).card,
    card_sdiff_add_card, union_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hw)

end Width
end MCCTheory.Grammar.Frontier
