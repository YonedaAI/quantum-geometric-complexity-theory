module

public import QGCT.Gap.Marks

/-!
# Where an unmarked input ceases to be live

At the first loss of liveness a gate is an AND. For every neighboring
vertex, the gate must turn on at the corresponding pair while being off
at the neighbor alone. Its companion operand cannot change between these
rows, so it is live at every neighbor. This forces the marked vertices
to cover all edges.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Finset

variable {P : Network} {x y z d : Bit} {i j : Vertex}

def Boundary (P : Network) (i : Vertex) (d : Bit) : Prop :=
  d ∈ P.gates ∧ (∀ j, Edge i j → ¬ Live j d) ∧
    ∃ x y, Start P i x ∧ P.args d = {x,y} ∧ ∀ j, Edge i j → Live j y

theorem boundary_and (hd : d ∈ P.gates) (hx : x ∈ P.args d)
    (hl : Live i x) (hn : ¬ Live i d) :
    ∃ y, x ≠ y ∧ P.args d = {x,y} ∧ d = meetBit x y := by
  obtain ⟨a,b,hne,ha,hg⟩ := P.valid _ hd
  rw [ha,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · refine ⟨_,hne,ha,?_⟩
    rcases hg with hg | rfl
    · exact hg
    · exact (hn (Bool.or_eq_true_iff.mpr (Or.inl hl))).elim
  · refine ⟨_,hne.symm,ha.trans (by ext; simp [or_comm]),?_⟩
    rcases hg with rfl | rfl
    · funext s
      exact Bool.and_comm _ _
    · exact (hn (Bool.or_eq_true_iff.mpr (Or.inr hl))).elim

theorem boundary_exists (ht : P.Trimmed seven) (hn : i ∉ marked P) :
    ∃ d, Boundary P i d := by
  obtain ⟨x,hx,hl,hf⟩ := live_last P i
  obtain ⟨d,hu⟩ := (uses_all ht).parent hx (fun he => output_not_live i (he ▸ hl))
  have hs := unmarked_start hn hx hl
  have he := unmarked_single hn hs hu
  have c := hs.1.some
  obtain ⟨y,hne,ha,hg⟩ := boundary_and he.gate he.edge hl (hf d hu)
  have hd (j : Vertex) (hj : Edge i j) : Falls (pair i j) (unit j) d :=
    (c.step he).root ht (edge_origin _ _ _) (edge_falls hj)
  refine ⟨d,he.gate,fun j hj => ?_,x,y,hs,ha,fun j hj => ?_⟩
  · exact fun h => Bool.noConfusion ((hd j hj).2.symm.trans h)
  · have hy : y ∈ P.args d := by simp [ha]
    have hw := c.sibling he hy hne.symm (edge_origin _ i j)
    have ht' := (hd j hj).1
    rw [hg] at ht'
    have h₁ : y (pair i j) = true := (Bool.and_eq_true_iff.mp ht').2
    by_contra h
    exact hw ⟨h₁, by simpa [Live] using h⟩

theorem Boundary.neighbor (h : Boundary P i d) (hj : Edge i j) :
    ∃ y ∈ P.args d, Live j y := by
  obtain ⟨x,y,_,ha,hg⟩ := h.2.2
  exact ⟨y,by simp [ha],hg j hj⟩

theorem Boundary.unique (ht : P.Trimmed seven) (h : Boundary P i d)
    (k : Boundary P j d) : i = j := by
  obtain ⟨x,y,hx,ha,_⟩ := h.2.2
  obtain ⟨u,v,hu,hb,hv⟩ := k.2.2
  have he : x ∈ P.args d := by simp [ha]
  rw [hb,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl
  · exact hx.unique ht hu
  · obtain ⟨a,he,hn⟩ := escaping_neighbor i j
    exact (hn (corridor_dominates ht hx.1.some (hv a he))).elim

theorem marked_cover (ht : P.Trimmed seven) (hi : i ∉ marked P) (h : Edge i j) :
    j ∈ marked P := by
  obtain ⟨d,hd,_,x,y,_,ha,hy⟩ := boundary_exists ht hi
  obtain ⟨k,hk,he⟩ := other_neighbor i j h
  have hp : y ∈ P.all := P.source hd (by simp [ha])
  by_contra hn
  have hs := unmarked_start hn hp (hy j h)
  exact he (corridor_dominates ht hs.1.some (hy k hk))

theorem marked_exact (ht : P.Trimmed seven) (hk : P.gates.card ≤ 9) :
    marked P = selectors :=
  cover_small _ (marked_bound ht hk) (fun _ hi _ he => marked_cover ht hi he)

end QGCT.Gap
