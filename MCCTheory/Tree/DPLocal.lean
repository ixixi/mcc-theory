module

public import MCCTheory.Tree.DPBounds

/-!
Equivalence between global vertex constraints and the local transitions.
A partial branch checks descent everywhere except at its top. The flag
remembers exactly the missing obligation for any future child folds.
-/

@[expose] public section
namespace MCCTheory.Tree.DP
open Finset
variable {V W : Type*} [DecidableEq V] {t u : Branch V} {x y : V}

namespace Branch

theorem edge_nodes (h : (x, y) ∈ t.edges) : x ∈ t.nodes ∧ y ∈ t.nodes := by
  induction t with
  | one v => simp [edges] at h
  | graft t u ih₁ ih₂ =>
    rw [edges, mem_insert, mem_union, Prod.mk.injEq] at h
    rw [nodes]
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨mem_union_left _ t.top_mem, mem_union_right _ u.top_mem⟩
    · exact ⟨mem_union_left _ (ih₁ h).1, mem_union_left _ (ih₁ h).2⟩
    · exact ⟨mem_union_right _ (ih₂ h).1, mem_union_right _ (ih₂ h).2⟩

def linked (t : Branch V) (x y : V) := (x, y) ∈ t.edges ∨ (y, x) ∈ t.edges

theorem linked.left (h : t.linked x y) : x ∈ t.nodes :=
  h.elim (fun h => (edge_nodes h).1) (fun h => (edge_nodes h).2)

def down (t : Branch V) (d : V → ℕ) (x : V) :=
  d x = 0 ∨ ∃ y, t.linked x y ∧ d y + 1 = d x

private theorem down_left (hd : Disjoint t.nodes u.nodes) (hx : x ∈ t.nodes) (d : V → ℕ) :
    (t.graft u).down d x ↔ t.down d x ∨ (x = t.top ∧ d u.top + 1 = d x) := by
  have hne : x ≠ u.top := fun h => disjoint_left.mp hd hx (h.symm ▸ u.top_mem)
  have hnot (y) : ¬ u.linked x y := fun h => disjoint_left.mp hd hx h.left
  have edge (y) : (t.graft u).linked x y ↔ t.linked x y ∨ (x = t.top ∧ y = u.top) := by
    specialize hnot y
    simp only [linked, edges, mem_insert, Prod.mk.injEq, mem_union] at *
    grind
  simp only [down, edge]
  grind

private theorem down_right (hd : Disjoint t.nodes u.nodes) (hx : x ∈ u.nodes) (d : V → ℕ) :
    (t.graft u).down d x ↔ u.down d x ∨ (x = u.top ∧ d t.top + 1 = d x) := by
  have hne : x ≠ t.top := fun h => disjoint_right.mp hd hx (h.symm ▸ t.top_mem)
  have hnot (y) : ¬ t.linked x y := fun h => disjoint_right.mp hd hx h.left
  have edge (y) : (t.graft u).linked x y ↔ u.linked x y ∨ (x = u.top ∧ y = t.top) := by
    specialize hnot y
    simp only [linked, edges, mem_insert, Prod.mk.injEq, mem_union] at *
    grind
  simp only [down, edge]
  grind

/-- A child root must be settled as soon as its branch is attached. -/
def settled (t : Branch V) (d : V → ℕ) :=
  ∀ x ∈ t.nodes, x ≠ t.top → t.down d x

private theorem settled_graft (hd : Disjoint t.nodes u.nodes) (d : V → ℕ) :
    (t.graft u).settled d ↔ t.settled d ∧ u.settled d ∧
      (u.down d u.top ∨ d t.top + 1 = d u.top) := by
  have hne : ∀ x ∈ u.nodes, x ≠ t.top :=
    fun _ hx h => disjoint_right.mp hd hx (h.symm ▸ t.top_mem)
  constructor
  · intro h
    refine ⟨fun x hx hxt => ?_, fun x hx hxu => ?_, ?_⟩
    · exact ((down_left hd hx d).mp (h x (mem_union_left _ hx) hxt)).resolve_right
        fun h => hxt h.1
    · exact ((down_right hd hx d).mp (h x (mem_union_right _ hx) (hne x hx))).resolve_right
        fun h => hxu h.1
    · simpa using (down_right hd u.top_mem d).mp
        (h u.top (mem_union_right _ u.top_mem) (hne _ u.top_mem))
  · rintro ⟨ht, hu, hh⟩ x hx hxt
    rcases mem_union.mp hx with hx | hx
    · exact (down_left hd hx d).mpr (.inl (ht x hx hxt))
    · apply (down_right hd hx d).mpr
      by_cases hxu : x = u.top
      · simpa [hxu] using hh
      · exact .inl (hu x hx hxu)

end Branch

namespace Model
variable [AddCommMonoid W] (M : Model V W) (f : V → Offer W)

/-- Exact result of following a prescribed labeling and local offers,
before checking any constraints. -/
def eval : Branch V → Option ℕ → Entry W
  | .one v, p => M.start p (f v)
  | .graft t u, p => M.merge (eval t p) (eval u (some (f t.top).label))

/-- Global constraints inside a partial branch. The top is the only vertex
that may still need an external descending neighbor. -/
def Legal (t : Branch V) : Prop :=
  (∀ v ∈ t.nodes, f v ∈ M.offers v ∧ (f v).label ≤ M.H) ∧
  (∀ x y, (x,y) ∈ t.edges → close (some (f x).label) (f y).label) ∧
  t.settled (fun v => (f v).label)

omit [DecidableEq V] in
theorem eval_label (t : Branch V) (p : Option ℕ) :
    (M.eval f t p).1.label = (f t.top).label := by
  induction t with
  | one v => rfl
  | graft t u ih _ => exact ih

/-- The flag at a child tells whether its lower neighbor already lies inside
its own branch or is its parent. A zero label is always ready. -/
theorem eval_ready (ht : t.Simple) (a : ℕ) :
    (M.eval f t (some a)).1.ready = true ↔
      t.down (fun v => (f v).label) t.top ∨ a + 1 = (f t.top).label := by
  induction t with
  | one v =>
    simp [eval, start, Branch.top, Branch.down, Branch.linked, Branch.edges]
    omega
  | graft t u ih _ =>
    obtain ⟨ht, _, hd⟩ := ht
    rw [eval]
    simp only [merge, Bool.or_eq_true, decide_eq_true_eq, ih ht, eval_label, Branch.top,
      Branch.down_left hd t.top_mem, true_and]
    exact or_right_comm

omit [AddCommMonoid W] in
private theorem legal_graft (hd : Disjoint t.nodes u.nodes) :
    M.Legal f (t.graft u) ↔ M.Legal f t ∧ M.Legal f u ∧
      close (some (f t.top).label) (f u.top).label ∧
      (u.down (fun v => (f v).label) u.top ∨ (f t.top).label + 1 = (f u.top).label) := by
  simp only [Legal, Branch.nodes, Branch.edges, Branch.settled_graft hd,
    mem_union, mem_insert, Prod.mk.injEq]
  constructor
  · rintro ⟨hn, he, hd₁, hd₂, hh⟩
    exact ⟨⟨fun v hv => hn v (.inl hv), fun x y h => he x y (.inr (.inl h)), hd₁⟩,
      ⟨fun v hv => hn v (.inr hv), fun x y h => he x y (.inr (.inr h)), hd₂⟩,
      he _ _ (.inl ⟨rfl, rfl⟩), hh⟩
  · rintro ⟨⟨hn₁, he₁, hd₁⟩, ⟨hn₂, he₂, hd₂⟩, hc, hh⟩
    refine ⟨fun v h => h.elim (hn₁ v) (hn₂ v), ?_, hd₁, hd₂, hh⟩
    rintro x y (⟨rfl, rfl⟩ | h | h)
    · exact hc
    · exact he₁ x y h
    · exact he₂ x y h

/-- The recurrence enforces exactly the global requirements inside the
branch, plus the single edge to the parent and the total budget bounds. -/
theorem run_iff (ht : t.Simple) (p : Option ℕ) (z : Entry W) :
    M.Run f t p z ↔ M.Legal f t ∧ close p (f t.top).label ∧
      M.fits (M.eval f t p).1 ∧ z = M.eval f t p := by
  induction t generalizing p z with
  | one v =>
    simp [Run, Legal, Branch.nodes, Branch.edges, Branch.top, Branch.settled, eval, allowed, fits, start]
    exact ⟨fun h => ⟨⟨h.1.1, h.1.2.2.1⟩, h.1.2.1, h.1.2.2, h.2⟩,
      fun h => ⟨⟨h.1.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩⟩
  | graft t u ih₁ ih₂ =>
    obtain ⟨ht, hu, hd⟩ := ht
    rw [Run, legal_graft M f hd, Branch.top, eval, ← eval_ready M f hu]
    constructor
    · rintro ⟨l, r, hl, hr, ⟨hready, hfit⟩, hz⟩
      obtain ⟨h₁, hc, _, rfl⟩ := (ih₁ ht p l).mp hl
      rw [eval_label] at hr
      obtain ⟨h₂, hc', _, rfl⟩ := (ih₂ hu _ r).mp hr
      exact ⟨⟨h₁, h₂, hc', hready⟩, hc, hfit, hz⟩
    · rintro ⟨⟨h₁, h₂, hc', hready⟩, hc, hfit, rfl⟩
      refine ⟨M.eval f t p, M.eval f u (some (f t.top).label),
        (ih₁ ht _ _).mpr ⟨h₁, hc, ?_, rfl⟩, ?_, ⟨hready, hfit⟩, rfl⟩
      · simp only [fits, merge] at hfit ⊢
        omega
      · rw [eval_label]
        apply (ih₂ hu _ _).mpr
        refine ⟨h₂, hc', ?_, rfl⟩
        have hh := (h₂.1 u.top u.top_mem).2
        simp only [fits, merge, eval_label] at hfit ⊢
        omega

end Model
end MCCTheory.Tree.DP
