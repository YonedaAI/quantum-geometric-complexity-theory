module

public import QGCT.Gap.PairOrigin

/-!
# The vertex cover forced by first shared uses

Every unmarked vertex has a gate where its singleton signal
disappears. All neighbors are present at the other operand.
These gates are distinct, and the marked vertices cover
the required edges.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {G : Pattern V n} {x y z f : Wire n} {i j : V}
variable {P : Scheme (rows G.coord)}

variable [Fintype V]

def marked (P : Scheme (rows G.coord)) : Finset V :=
  univ.filter fun i => ∃ x ∈ P.forks, Start P i x

@[simp] theorem mem_marked : i ∈ marked P ↔ ∃ x ∈ P.forks, Start P i x := by
  simp [marked]

theorem single (hn : i ∉ marked P) (h : Start P i x) (hu : y ∈ P.users x) :
    P.Unique x y :=
  Net.unique_of_not_fork hu fun hx => hn (mem_marked.mpr ⟨x,hx,h⟩)

theorem starts (hn : i ∉ marked P) (hx : x ∈ P.all) (hl : Lit G i x) : Start P i x := by
  by_contra h
  let D := P.all.filter fun y => Lit G i y ∧ ¬ Start P i y
  obtain ⟨y,hy,hm⟩ := D.exists_min_image P.rank ⟨x,mem_filter.mpr ⟨hx,hl,h⟩⟩
  obtain ⟨hw,he,hf⟩ := mem_filter.mp hy
  apply hf
  refine ⟨?_,he⟩
  rcases P.mem_all.mp hw with hi|hg
  · rw [(live_origin P i).input _ hi he]
    exact ⟨Net.Corridor.beginAt _ (mem_base.mpr ⟨_,rfl⟩)⟩
  obtain ⟨z,hz,hu⟩ := (live_origin P i).gate _ hg he
  have hs : Start P i z := by
    by_contra h'
    exact (P.lower hg hz).not_ge (hm _ (mem_filter.mpr ⟨P.source hg hz,hu,h'⟩))
  exact ⟨hs.1.some.step (single hn hs (Net.mem_users.mpr ⟨hg,hz⟩))⟩

omit [Fintype V] in
theorem last (P : Scheme (rows G.coord)) (i : V) :
    ∃ x ∈ P.all, Lit G i x ∧ ∀ y ∈ P.users x, ¬ Lit G i y := by
  let D := P.all.filter (Lit G i)
  obtain ⟨x,hx,hm⟩ := D.exists_max_image P.rank
    ⟨source (G.coord i),mem_filter.mpr ⟨P.inp (mem_base.mpr ⟨_,rfl⟩),
      by simp [Lit,source,point]⟩⟩
  obtain ⟨hw,hl⟩ := mem_filter.mp hx
  refine ⟨x,hw,hl,fun y hy he => ?_⟩
  obtain ⟨hg,hu⟩ := Net.mem_users.mp hy
  exact (P.lower hg hu).not_ge (hm y (mem_filter.mpr ⟨P.node hg,he⟩))

def Boundary (P : Scheme (rows G.coord)) (i : V) (d : Wire n) :=
  d ∈ P.gates ∧ (∀ j, Lit G j d → Below G.edge i j) ∧ ¬ Lit G i d ∧ (∀ j, G.edge i j → ¬ Lit G j d) ∧
    ∃ x y, Start P i x ∧ P.args d = {x,y} ∧ ∀ j, G.edge i j → Lit G j y

variable {d : Wire n}

theorem boundary (ht : P.Used f) (hf : Reads G f) (hn : i ∉ marked P) :
    ∃ d, Boundary P i d := by
  obtain ⟨x,hx,hl,he⟩ := last P i
  obtain ⟨d,hu⟩ := ht.parent hx (fun h => Bool.noConfusion
    ((h ▸ hl : Lit G i f).symm.trans (hf.point i)))
  have hs := starts hn hx hl
  have hv := single hn hs hu
  have hc := hs.1.some
  have hd (j) (hj : G.edge i j) :
      drop (line (G.coord i) (G.coord j)) (point (G.coord j)) d :=
    (hc.step hv).root ht.toTrimmed (edge_origin P i j) ⟨(hf.pair i j).mpr hj,hf.point j⟩
  have hx' : ∃ y, x ≠ y ∧ P.args d = {x,y} := by
    obtain ⟨a,b,hne,ha,_⟩ := P.valid _ hv.gate
    have hm := hv.edge
    rw [ha,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact ⟨_,hne,ha⟩
    exact ⟨_,hne.symm,ha.trans (by ext; simp [or_comm])⟩
  obtain ⟨y,hne,ha⟩ := hx'
  refine ⟨d,hv.gate,fun _ => corridor ht.toTrimmed hf (hc.step hv),he d hu,fun j hj h => Bool.noConfusion (h.symm.trans (hd j hj).2),
    x,y,hs,ha,?_⟩
  intro j hj
  have hl' := (hd j hj).1
  have hd' : drop (line (G.coord i) (G.coord j)) (point (G.coord i)) d :=
    ⟨hl',Bool.eq_false_iff.mpr (he d hu)⟩
  have ho := directed (P:=P) (i:=G.coord j) (in_line G i j) (in_point G i)
    (by intro l hp ht; simp [point,line] at hp ht; exact hp.resolve_left ht)
  obtain ⟨v,hm,hv'⟩ := ho.gate _ hv.gate hd'
  rw [ha,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl
  · exact Bool.noConfusion (hl.symm.trans hv'.2)
  by_contra h
  exact hc.sibling hv (show v ∈ P.args d by simp [ha]) hne.symm (edge_origin P i j)
    ⟨hv'.1,Bool.eq_false_iff.mpr h⟩

omit [Fintype V] in
theorem Boundary.unique (ht : P.Trimmed f) (hf : Reads G f)
    (h : Boundary P i d) (k : Boundary P j d) : i = j := by
  obtain ⟨x,y,hx,ha,_⟩ := h.2.2.2.2
  obtain ⟨u,v,hu,hb,hv⟩ := k.2.2.2.2
  have he : x ∈ P.args d := by simp [ha]
  rw [hb,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl
  · exact hx.unique ht hf hu
  obtain ⟨a,he,hn⟩ := G.escapes i j
  exact (hn (corridor ht hf hx.1.some (hv a he))).elim

theorem marked_cover (ht : P.Used f) (hf : Reads G f) (hi : i ∉ marked P) (h : G.edge i j) :
    j ∈ marked P := by
  obtain ⟨d,hd,_,_,_,x,y,_,ha,hy⟩ := boundary ht hf hi
  obtain ⟨k,hk,he⟩ := G.other i j h
  have hp : y ∈ P.all := P.source hd (by simp [ha])
  by_contra hn
  have hs := starts hn hp (hy j h)
  exact he (corridor ht.toTrimmed hf hs.1.some (hy k hk))

end QGCT.Gap.PairTests
