module

public import MCCTheory.Tree.Optimization

/-!
The distance-label recurrence of Section 4. A branch folds in the children
of its root one at a time. The input lists local costs by label and exact
error count. A table has at most one value for each key.
-/

@[expose] public section
namespace MCCTheory.Tree.DP

open Finset

variable {V W : Type*}

/-- `graft t u` adds the whole branch `u` as the next child of the root of `t`. -/
inductive Branch (V : Type*) where
  | one (v : V)
  | graft (t u : Branch V)

def Branch.top : Branch V → V
  | .one v => v
  | .graft t _ => t.top

section Shape
variable [DecidableEq V]

def Branch.nodes : Branch V → Finset V
  | .one v => {v}
  | .graft t u => t.nodes ∪ u.nodes

def Branch.edges : Branch V → Finset (V × V)
  | .one _ => ∅
  | .graft t u => insert (t.top, u.top) (t.edges ∪ u.edges)

/-- No vertex occurs twice in the decomposition. -/
def Branch.Simple : Branch V → Prop
  | .one _ => True
  | .graft t u => t.Simple ∧ u.Simple ∧ Disjoint t.nodes u.nodes

theorem Branch.top_mem (t : Branch V) : t.top ∈ t.nodes := by
  induction t with
  | one v => simp [top, nodes]
  | graft t u ih _ => exact mem_union_left _ ih

end Shape

/-- Local cost with the chosen label and exact credits spent at a vertex. -/
structure Offer (W : Type*) where
  label : ℕ
  credits : ℕ
  price : W
  deriving DecidableEq

/-- Parameters and the given local tables. -/
structure Model (V W : Type*) where
  H : ℕ
  s : ℕ
  D : ℕ
  slot : W
  edge : W
  offers : V → Finset (Offer W)

/-- The parent label is an external index. `ready` means a descending edge
has already been found or the label is zero. -/
structure Key where
  label : ℕ
  count : ℕ
  credits : ℕ
  ready : Bool
  deriving DecidableEq

abbrev Entry (W : Type*) := Key × W

namespace Model
variable (M : Model V W) [AddCommMonoid W] [LinearOrder W]

def fits (k : Key) : Prop :=
  k.label ≤ M.H ∧ k.count ≤ M.s ∧ k.credits ≤ M.D

/-- Only a zero label is allowed at the root. Other labels differ from
their parent's label by at most one. -/
def close (p : Option ℕ) (d : ℕ) : Prop :=
  match p with
  | none => d = 0
  | some n => d ≤ n + 1 ∧ n ≤ d + 1

def start (p : Option ℕ) (z : Offer W) : Entry W :=
  let chosen := p.isSome ∧ z.label = 0
  let ready := decide (z.label = 0 ∨ p = some (z.label - 1))
  (⟨z.label, if chosen then 1 else 0, z.credits, ready⟩,
    z.price + if chosen then M.slot else 0)

/-- The edge into the child is charged once exactly when that branch has
a positive center count. -/
def merge (l r : Entry W) : Entry W :=
  (⟨l.1.label, l.1.count + r.1.count, l.1.credits + r.1.credits,
      l.1.ready || decide (r.1.label + 1 = l.1.label)⟩,
    l.2 + r.2 + if 0 < r.1.count then M.edge else 0)

def allowed (p : Option ℕ) (v : V) (z : Offer W) : Prop :=
  z ∈ M.offers v ∧ close p z.label ∧ M.fits (M.start p z).1

def accept (l r : Entry W) : Prop :=
  r.1.ready = true ∧ M.fits (M.merge l r).1

/-- A certificate uses one local choice per vertex. No optimization is
performed here. Choices at vertices outside a branch are ignored. -/
def Run (f : V → Offer W) : Branch V → Option ℕ → Entry W → Prop
  | .one v, p, z => M.allowed p v (f v) ∧ z = M.start p (f v)
  | .graft t u, p, z => ∃ l r, Run f t p l ∧ Run f u (some l.1.label) r ∧
      M.accept l r ∧ z = M.merge l r

/-- Keep a single minimum price per key, including in the presence of ties. -/
def prune (S : Finset (Entry W)) : Finset (Entry W) :=
  S.filter fun x => ∀ y ∈ S, y.1 = x.1 → x.2 ≤ y.2

instance (p : Option ℕ) (v : V) : DecidablePred (M.allowed p v) := by
  intro z
  unfold allowed close fits
  cases p <;> simp only <;> infer_instance

instance (l : Entry W) : DecidablePred (M.accept l) := by
  intro r
  unfold accept fits
  infer_instance

def initial (v : V) (p : Option ℕ) :=
  ((M.offers v).filter (M.allowed p v)).image (M.start p)

def join (L : Finset (Entry W)) (R : Option ℕ → Finset (Entry W)) :=
  L.biUnion fun l => ((R (some l.1.label)).filter (M.accept l)).image (M.merge l)

/-- One side of a join has already accumulated all earlier children.
The other side uses its parent's current label as the external index. -/
def table : Branch V → Option ℕ → Finset (Entry W)
  | .one v, p => prune (M.initial v p)
  | .graft t u, p => prune (M.join (table t p) (table u))

variable {M} {x y : Entry W} {S : Finset (Entry W)}
variable {t u : Branch V} {p : Option ℕ} {f g : V → Offer W}

omit [AddCommMonoid W] in
theorem prune_subset (S : Finset (Entry W)) : prune S ⊆ S := filter_subset _ _

omit [AddCommMonoid W] in
theorem prune_unique (hx : x ∈ prune S) (hy : y ∈ prune S) (heq : x.1 = y.1) : x = y := by
  obtain ⟨hx, hminx⟩ := mem_filter.mp hx
  obtain ⟨hy, hminy⟩ := mem_filter.mp hy
  exact Prod.ext heq ((hminx y hy heq.symm).antisymm (hminy x hx heq))

omit [AddCommMonoid W] in
private theorem prune_lower (hx : x ∈ S) :
    ∃ y ∈ prune S, y.1 = x.1 ∧ y.2 ≤ x.2 := by
  let U := S.filter fun z => z.1 = x.1
  have hm : x ∈ U := mem_filter.mpr ⟨hx, rfl⟩
  obtain ⟨y, hy, hmin⟩ := U.exists_min_image Prod.snd ⟨x, hm⟩
  obtain ⟨hy, heq⟩ := mem_filter.mp hy
  exact ⟨y, mem_filter.mpr ⟨hy, fun z hz h => hmin z (mem_filter.mpr ⟨hz, h.trans heq⟩)⟩,
    heq, hmin x hm⟩

omit [LinearOrder W] in
private theorem Run.congr [DecidableEq V] (h : M.Run f t p x)
    (heq : ∀ v ∈ t.nodes, f v = g v) : M.Run g t p x := by
  induction t generalizing p x with
  | one v =>
    rw [Run] at h ⊢
    rwa [← heq v (by simp [Branch.nodes])]
  | graft t u ht hu =>
    rw [Run] at h ⊢
    obtain ⟨l, r, hl, hr, hacc, rfl⟩ := h
    exact ⟨l, r, ht hl (fun v hv => heq v (mem_union_left _ hv)),
      hu hr (fun v hv => heq v (mem_union_right _ hv)), hacc, rfl⟩

private theorem mem_join {L : Finset (Entry W)} {R : Option ℕ → Finset (Entry W)} :
    x ∈ M.join L R ↔ ∃ l ∈ L, ∃ r ∈ R (some l.1.label), M.accept l r ∧ M.merge l r = x := by
  simp [join, and_assoc]

/-- Each retained table entry has a global assignment of local choices. -/
theorem table_sound [DecidableEq V] (ht : t.Simple) (hx : x ∈ M.table t p) :
    ∃ f, M.Run f t p x := by
  induction t generalizing p x with
  | one v =>
    rw [table] at hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (prune_subset _ hx)
    exact ⟨fun _ => z, by rw [Run]; exact ⟨(mem_filter.mp hz).2, rfl⟩⟩
  | graft t u ih₁ ih₂ =>
    rw [table] at hx
    obtain ⟨l, hl, r, hr, hacc, rfl⟩ := mem_join.mp (prune_subset _ hx)
    obtain ⟨hs, hu, hd⟩ := ht
    obtain ⟨f, hf⟩ := ih₁ hs hl
    obtain ⟨g, hg⟩ := ih₂ hu hr
    refine ⟨fun v => if v ∈ t.nodes then f v else g v, ?_⟩
    rw [Run]
    exact ⟨l, r, hf.congr (fun v hv => by simp [hv]),
      hg.congr (fun v hv => by simp [disjoint_right.mp hd hv]), hacc, rfl⟩

theorem table_unique (hx : x ∈ M.table t p) (hy : y ∈ M.table t p) (heq : x.1 = y.1) :
    x = y := by
  cases t <;> rw [table] at hx hy <;> exact prune_unique hx hy heq

variable [IsOrderedAddMonoid W]

/-- Keeping only a cheapest value for each key cannot destroy any better
continuation. In particular it preserves the exact credit and slot counts. -/
theorem table_complete (hx : M.Run f t p x) :
    ∃ y ∈ M.table t p, y.1 = x.1 ∧ y.2 ≤ x.2 := by
  induction t generalizing p x with
  | one v =>
    rw [Run] at hx
    rw [table]
    exact prune_lower (mem_image.mpr ⟨f v, mem_filter.mpr ⟨hx.1.1, hx.1⟩, hx.2.symm⟩)
  | graft t u ih₁ ih₂ =>
    rw [Run] at hx
    obtain ⟨l, r, hl, hr, hacc, rfl⟩ := hx
    obtain ⟨l', hl', hkl, hvl⟩ := ih₁ hl
    obtain ⟨r', hr', hkr, hvr⟩ := ih₂ hr
    have hmem : M.merge l' r' ∈ M.join (M.table t p) (M.table u) := by
      refine mem_join.mpr ⟨l', hl', r', by rwa [hkl], ?_, rfl⟩
      simpa only [accept, merge, hkl, hkr] using hacc
    obtain ⟨z, hz, hk, hv⟩ := prune_lower hmem
    rw [table]
    refine ⟨z, hz, hk.trans (by simp only [merge, hkl, hkr]), hv.trans ?_⟩
    simp only [merge, hkr]
    exact add_le_add (add_le_add hvl hvr) le_rfl

/-- Exact per-cell recurrence. An empty cell represents an infeasible key,
and a stored price has a witness attaining the minimum at that key. -/
theorem table_exact [DecidableEq V] (ht : t.Simple) (k : Key) (c : W) :
    (k, c) ∈ M.table t p ↔ IsLeast {v | ∃ f, M.Run f t p (k, v)} c := by
  constructor
  · intro h
    refine ⟨table_sound ht h, ?_⟩
    rintro _ ⟨f, hf⟩
    obtain ⟨z, hz, hk, hv⟩ := table_complete hf
    rwa [table_unique hz h hk] at hv
  · rintro ⟨⟨f, hf⟩, hmin⟩
    obtain ⟨⟨k', c'⟩, hz, hk, hv⟩ := table_complete hf
    change k' = k at hk
    subst k'
    have he : c' = c := le_antisymm hv (hmin (table_sound ht hz))
    rwa [← he]

/-- The final root table minimizes over all feasible credits and slot counts. -/
theorem root_min [DecidableEq V] (ht : t.Simple) (hx : M.Run f t none x) :
    ∃ y ∈ M.table t none, IsLeast {v | ∃ g k, M.Run g t none (k, v)} y.2 := by
  obtain ⟨z, hz, _⟩ := table_complete hx
  obtain ⟨y, hy, hmin⟩ := (M.table t none).exists_min_image Prod.snd ⟨z, hz⟩
  obtain ⟨g, hg⟩ := table_sound ht hy
  refine ⟨y, hy, ⟨g, y.1, hg⟩, ?_⟩
  rintro v ⟨g', k', hv⟩
  obtain ⟨z', hz', _, hle⟩ := table_complete hv
  exact (hmin z' hz').trans hle

end Model
end MCCTheory.Tree.DP
