module

public import MCCTheory.Tree.DPLocal

/-! Every finite root-path tree can be folded by the branching recurrence. -/

@[expose] public section
namespace MCCTheory.Tree.DP
open Finset
variable {V E : Type*}

private theorem attach [DecidableEq V] {t : Branch V} (ht : t.Simple)
    {x y : V} (hx : x ∈ t.nodes) (hy : y ∉ t.nodes) :
    ∃ u : Branch V, u.Simple ∧ u.top = t.top ∧ u.nodes = insert y t.nodes ∧
      u.edges = insert (x,y) t.edges := by
  induction t with
  | one v =>
    obtain rfl : x = v := mem_singleton.mp hx
    refine ⟨.graft (.one x) (.one y), ⟨trivial, trivial, ?_⟩, rfl, ?_, ?_⟩
    · exact disjoint_singleton_right.mpr hy
    · ext v; simp [Branch.nodes, or_comm]
    · simp [Branch.edges, Branch.top]
  | graft t u ih₁ ih₂ =>
    obtain ⟨ht, hu, hd⟩ := ht
    rw [Branch.nodes, mem_union] at hx
    rw [Branch.nodes, mem_union, not_or] at hy
    rcases hx with h | h
    · obtain ⟨t', hs, hr, hn, he⟩ := ih₁ ht h hy.1
      refine ⟨.graft t' u, ⟨hs, hu, ?_⟩, hr, ?_, ?_⟩
      · rw [hn, disjoint_insert_left]
        exact ⟨hy.2, hd⟩
      · simp [Branch.nodes, hn]
      · simp [Branch.edges, he, hr, insert_comm]
    · obtain ⟨u', hs, hr, hn, he⟩ := ih₂ hu h hy.2
      refine ⟨.graft t u', ⟨ht, hs, ?_⟩, rfl, ?_, ?_⟩
      · rw [hn, disjoint_insert_right]
        exact ⟨hy.1, hd⟩
      · simp [Branch.nodes, hn]
      · simp [Branch.edges, he, hr, insert_comm]

variable [DecidableEq E] {T : Rooted E} {t : Branch (Finset E)}

/-- A fold with precisely the vertices and parent-child edges of the tree. -/
structure Represents (T : Rooted E) (t : Branch (Finset E)) : Prop where
  simple : t.Simple
  root : t.top = ∅
  nodes : ∀ x, x ∈ t.nodes ↔ T.Vertex x
  edges : ∀ x y, (x,y) ∈ t.edges ↔ ∃ e, x = T.before e ∧ y = T.tip e

private theorem build_fold (T : Rooted E) (U : Finset E)
    (hu : ∀ e ∈ U, T.before e ⊆ U) :
    ∃ t : Branch (Finset E), t.Simple ∧ t.top = ∅ ∧
      t.nodes = insert ∅ (U.image T.tip) ∧
      t.edges = U.image (fun e => (T.before e, T.tip e)) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | h
    · exact ⟨.one ∅, trivial, rfl, by simp [Branch.nodes], by simp [Branch.edges]⟩
    obtain ⟨e, he, hm⟩ := U.exists_max_image (fun d => (T.before d).card) h
    have hclosed : ∀ d ∈ U.erase e, T.before d ⊆ U.erase e := by
      intro d hd a ha
      have hdu := (mem_erase.mp hd).2
      refine mem_erase.mpr ⟨?_, hu d hdu ha⟩
      rintro rfl
      have hl := card_le_card (Rooted.tip_subset (T.parent d) ha)
      rw [Rooted.tip, card_insert_of_notMem (T.fresh _)] at hl
      exact Nat.not_succ_le_self _ (hl.trans (hm d hdu))
    obtain ⟨t, ht, hr, hn, hedge⟩ := ih _ (erase_ssubset he) hclosed
    have hprev : T.before e ∈ t.nodes := by
      rw [hn, mem_insert]
      rcases T.parent e with h | ⟨d, hd⟩
      · exact .inl h
      have hmem : d ∈ T.before e := hd.symm ▸ mem_insert_self ..
      exact .inr (mem_image.mpr ⟨d, mem_erase.mpr
        ⟨fun h => T.fresh e (h ▸ hmem), hu e he hmem⟩, hd.symm⟩)
    have hfresh : T.tip e ∉ t.nodes := by
      rw [hn, mem_insert]
      rintro (h | h)
      · exact (insert_nonempty _ _).ne_empty h
      obtain ⟨d, hd, hde⟩ := mem_image.mp h
      have hed : e ∈ T.tip d := hde.symm ▸ mem_insert_self ..
      have he' : e ∈ T.before d := (mem_insert.mp hed).resolve_left (mem_erase.mp hd).1.symm
      exact notMem_erase e U (hclosed d hd he')
    obtain ⟨u, hs, hu, hn', he'⟩ := attach ht hprev hfresh
    refine ⟨u, hs, hu.trans hr, ?_, ?_⟩
    · rw [hn', hn, insert_comm, ← image_insert, insert_erase he]
    · rw [he', hedge]
      exact (image_insert (f := fun e => (T.before e, T.tip e)) (a := e) (s := U.erase e)).symm.trans
        (by rw [insert_erase he])

/-- The branch representation imposes no extra restriction on the tree. -/
theorem exists_representation [Fintype E] (T : Rooted E) : ∃ t, Represents T t := by
  obtain ⟨t, ht, hr, hn, he⟩ := build_fold T univ (fun _ _ => subset_univ _)
  refine ⟨t, ht, hr, fun x => ?_, fun x y => ?_⟩
  · simp [hn, Rooted.Vertex, eq_comm]
  · simp [he, eq_comm]

theorem Represents.linked (h : Represents T t) (x y : Finset E) :
    t.linked x y ↔ T.Adjacent x y := by
  rw [Branch.linked, h.edges, h.edges, Rooted.Adjacent]
  simp only [exists_or, and_comm (b := x = _)]

variable {W : Type*} [AddCommMonoid W]

/-- At the actual root the recursive checks are equivalent to the distance
label conditions and the feasibility of the chosen local options. -/
theorem Represents.run_root_iff (h : Represents T t) (M : Model (Finset E) W)
    (f : Finset E → Offer W) (z : Entry W) :
    M.Run f t none z ↔ T.Labels (fun x => (f x).label) ∧
      (∀ x, T.Vertex x → f x ∈ M.offers x ∧ (f x).label ≤ M.H) ∧
      M.fits (M.eval f t none).1 ∧ z = M.eval f t none := by
  rw [M.run_iff f h.simple, h.root, Model.close]
  constructor
  · rintro ⟨⟨hloc, hedge, hdesc⟩, hroot, hfit, heq⟩
    refine ⟨⟨hroot, ?_, ?_⟩, fun v hv => hloc v ((h.nodes v).mpr hv), hfit, heq⟩
    · intro x y hadj
      rcases (h.linked x y).mpr hadj with hxy | hyx
      · exact (hedge x y hxy).2
      · exact (hedge y x hyx).1
    · intro x hx hpos
      have hne : x ≠ t.top := by
        rw [h.root]
        rintro rfl
        exact hpos.ne' hroot
      obtain ⟨y, hxy, hd⟩ :=
        (hdesc x ((h.nodes x).mpr hx) hne).resolve_left hpos.ne'
      exact ⟨y, (h.linked x y).mp hxy, hd⟩
  · rintro ⟨hd, hloc, hfit, heq⟩
    refine ⟨⟨fun v hv => hloc v ((h.nodes v).mp hv), ?_, ?_⟩, hd.root, hfit, heq⟩
    · intro x y hxy
      have hadj := (h.linked x y).mp (.inl hxy)
      exact ⟨hd.lip hadj.symm, hd.lip hadj⟩
    · intro x hx _
      by_cases hzero : (f x).label = 0
      · exact .inl hzero
      obtain ⟨y, hxy, hstep⟩ := hd.descent ((h.nodes x).mp hx) (Nat.pos_of_ne_zero hzero)
      exact .inr ⟨y, (h.linked x y).mpr hxy, hstep⟩

end MCCTheory.Tree.DP
