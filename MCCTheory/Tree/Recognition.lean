module

public import MCCTheory.Tree.Paths
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin

/-!
Recognition of path-incidence matrices after a common column has been
chosen and removed. Each remaining column retains its own edge label.
-/

@[expose] public section
namespace MCCTheory.Tree
open Finset

variable {I E : Type*}

/-- Rows using column `e`. The binary matrix is given by its row supports. -/
def column (p : I → Finset E) (e : E) : Set I := {i | e ∈ p i}

/-- Any two columns sharing a row have nested supports. -/
def Laminar (p : I → Finset E) : Prop :=
  ∀ e f, (column p e ∩ column p f).Nonempty →
    column p e ⊆ column p f ∨ column p f ⊆ column p e

variable [DecidableEq E] {p : I → Finset E}

/-- Edges on a common root path have comparable prefixes. -/
theorem laminar_of_rooted {T : Rooted E} (hp : ∀ i, T.Vertex (p i)) : Laminar p := by
  rintro e f ⟨i, hi, hj⟩
  have he : T.Vertex (T.tip e) := .inr ⟨e, rfl⟩
  have hf : T.Vertex (T.tip f) := .inr ⟨f, rfl⟩
  rcases Rooted.comparable he hf (hp i) (Rooted.tip_subset (hp i) hi)
      (Rooted.tip_subset (hp i) hj) with h | h
  · exact Or.inr fun ⦃j⦄ hfj => Rooted.tip_subset (hp j) hfj (h (mem_insert_self ..))
  · exact Or.inl fun ⦃j⦄ hej => Rooted.tip_subset (hp j) hej (h (mem_insert_self ..))

variable [Fintype E]

/-- Predecessors are strict supersets of a nonempty support, with an arbitrary
fixed order on repetitions of that same support. Empty columns stand alone. -/
private def precedes (p : I → Finset E) (e f : E) : Prop :=
  (column p f).Nonempty ∧ column p f ⊆ column p e ∧
    (column p f = column p e → Fintype.equivFin E e < Fintype.equivFin E f)

omit [DecidableEq E] in
private theorem precedes_trans {e f g : E} (hef : precedes p e f) (hfg : precedes p f g) :
    precedes p e g := by
  refine ⟨hfg.1, hfg.2.1.trans hef.2.1, fun h => ?_⟩
  have hfe : column p f = column p e :=
    Set.Subset.antisymm hef.2.1 (h ▸ hfg.2.1)
  exact lt_trans (hef.2.2 hfe) (hfg.2.2 (h.trans hfe.symm))

omit [DecidableEq E] in
private theorem precedes_total (hl : Laminar p) {e f : E} (hne : e ≠ f)
    (h : (column p e ∩ column p f).Nonempty) : precedes p e f ∨ precedes p f e := by
  obtain ⟨i, he, hf⟩ := h
  by_cases heq : column p f = column p e
  · rcases lt_or_gt_of_ne ((Fintype.equivFin E).injective.ne hne) with hlt | hgt
    · exact Or.inl ⟨⟨i, hf⟩, heq.subset, fun _ => hlt⟩
    · exact Or.inr ⟨⟨i, he⟩, heq.symm.subset, fun _ => hgt⟩
  · rcases hl e f ⟨i, he, hf⟩ with hsub | hsub
    · exact Or.inr ⟨⟨i, he⟩, hsub, fun h => (heq h.symm).elim⟩
    · exact Or.inl ⟨⟨i, hf⟩, hsub, fun h => (heq h).elim⟩

private noncomputable def preds (p : I → Finset E) (e : E) : Finset E := by
  classical
  exact univ.filter fun d => precedes p d e

omit [DecidableEq E] in
private theorem mem_preds {e f : E} : e ∈ preds p f ↔ precedes p e f := by
  classical
  simp [preds]

omit [DecidableEq E] in
private theorem fresh_preds (p : I → Finset E) (e : E) : e ∉ preds p e :=
  fun h => (lt_irrefl _) ((mem_preds.mp h).2.2 rfl)

/-- A nonempty downward-closed chain is determined by its deepest edge. -/
private theorem chain_path (hl : Laminar p) (S : Finset E)
    (hdown : ∀ e ∈ S, preds p e ⊆ S)
    (hchain : ∀ e ∈ S, ∀ f ∈ S, (column p e ∩ column p f).Nonempty) :
    S = ∅ ∨ ∃ e, S = insert e (preds p e) := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  obtain ⟨e, he, hmax⟩ := S.exists_max_image (fun d => (preds p d).card) h
  refine Or.inr ⟨e, Finset.Subset.antisymm ?_ (insert_subset he (hdown e he))⟩
  intro f hf
  by_cases heq : f = e
  · exact mem_insert.mpr (Or.inl heq)
  rcases precedes_total hl heq (hchain f hf e he) with hfe | hef
  · exact mem_insert_of_mem (mem_preds.mpr hfe)
  · have hlt : preds p e ⊂ preds p f := by
      refine ⟨fun d hd => mem_preds.mpr (precedes_trans (mem_preds.mp hd) hef), ?_⟩
      exact fun hsub => fresh_preds p e (hsub (mem_preds.mpr hef))
    exact ((card_lt_card hlt).not_ge (hmax f hf)).elim

/-- A tree using all the column labels, including repetitions. Every unused
column labels a leaf edge from the root. -/
theorem Laminar.exists_rooted (hl : Laminar p) :
    ∃ T : Rooted E, (∀ i, T.Vertex (p i)) ∧ (∀ e, column p e = ∅ →
      T.before e = ∅ ∧ ∀ d, e ∉ T.before d) := by
  have hparent : ∀ e, preds p e = ∅ ∨ ∃ d, preds p e = insert d (preds p d) := by
    intro e
    apply chain_path hl
    · exact fun f hf d hd =>
        mem_preds.mpr (precedes_trans (mem_preds.mp hd) (mem_preds.mp hf))
    · intro f hf g hg
      obtain ⟨i, hi⟩ := (mem_preds.mp hf).1
      exact ⟨i, (mem_preds.mp hf).2.1 hi, (mem_preds.mp hg).2.1 hi⟩
  refine ⟨⟨preds p, fresh_preds p, hparent⟩, fun i => ?_, fun e he => ?_⟩
  · exact chain_path hl (p i) (fun _ hf _ hd => (mem_preds.mp hd).2.1 hf)
      (fun _ hf _ hg => ⟨i, hf, hg⟩)
  · constructor
    · apply Finset.eq_empty_of_forall_notMem
      intro d hd
      exact (mem_preds.mp hd).1.ne_empty he
    · intro d hed
      obtain ⟨i, hi⟩ := (mem_preds.mp hed).1
      exact Set.notMem_empty i (he ▸ (mem_preds.mp hed).2.1 hi)

/-- The laminar-support criterion for a binary matrix after deleting the
designated common column. The index type of rows need not be finite. -/
theorem laminar_iff_rooted (p : I → Finset E) :
    Laminar p ↔ ∃ T : Rooted E, ∀ i, T.Vertex (p i) := by
  constructor
  · intro h
    obtain ⟨T, hp, _⟩ := h.exists_rooted
    exact ⟨T, hp⟩
  · rintro ⟨T, hp⟩
    exact laminar_of_rooted hp

end MCCTheory.Tree
