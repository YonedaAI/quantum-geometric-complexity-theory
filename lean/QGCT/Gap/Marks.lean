module

public import QGCT.Gap.Live

/-!
# First live forks

Mark a vertex when its input can reach a fork along a path of unique
uses and the fork is still live there. Different vertices cannot claim
the same fork, because their neighborhoods would coincide.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Finset

variable {P : Network} {x y : Bit} {i j : Vertex}

def Start (P : Network) (i : Vertex) (x : Bit) : Prop :=
  Nonempty (P.Corridor (input i) x) ∧ Live i x

def marked (P : Network) : Finset Vertex :=
  univ.filter (fun i => ∃ x ∈ P.forks, Start P i x)

@[simp] theorem mem_marked : i ∈ marked P ↔ ∃ x ∈ P.forks, Start P i x := by
  simp [marked]

theorem Start.unique (ht : P.Trimmed seven) (h : Start P i x) (k : Start P j x) :
    i = j :=
  no_twins i j (corridor_dominates ht h.1.some k.2) (corridor_dominates ht k.1.some h.2)

theorem marked_le (ht : P.Trimmed seven) : (marked P).card ≤ P.forks.card := by
  choose! w hw he using fun i (hi : i ∈ marked P) => mem_marked.mp hi
  apply card_le_card_of_injOn w hw
  intro i hi j hj hij
  have h := he i hi
  rw [hij] at h
  exact h.unique ht (he j hj)

theorem marked_bound (ht : P.Trimmed seven) (hk : P.gates.card ≤ 9) : (marked P).card ≤ 3 := by
  have hu := (uses_all ht).fork_bound
  rw [card_seven] at hu
  exact (marked_le ht).trans (by omega)

theorem unmarked_single (hn : i ∉ marked P) (h : Start P i x) (hu : y ∈ P.users x) :
    P.Unique x y :=
  Net.unique_of_not_fork hu (fun hx => hn (mem_marked.mpr ⟨x,hx,h⟩))

theorem unmarked_start (hn : i ∉ marked P) (hx : x ∈ P.all) (hl : Live i x) :
    Start P i x := by
  by_contra h
  let D := P.all.filter (fun y => Live i y ∧ ¬ Start P i y)
  obtain ⟨y,hy,hm⟩ := D.exists_min_image P.rank ⟨x,mem_filter.mpr ⟨hx,hl,h⟩⟩
  obtain ⟨hw,he,hf⟩ := mem_filter.mp hy
  apply hf
  refine ⟨?_,he⟩
  rcases P.mem_all.mp hw with hi | hg
  · rw [(live_origin P i).input _ hi he]
    exact ⟨Net.Corridor.beginAt _ (input_vertex i)⟩
  obtain ⟨z,hz,hu⟩ := (live_origin P i).gate _ hg he
  have hs : Start P i z := by
    by_contra h'
    exact (P.lower hg hz).not_ge (hm _ (mem_filter.mpr ⟨P.source hg hz,hu,h'⟩))
  exact ⟨hs.1.some.step (unmarked_single hn hs (Net.mem_users.mpr ⟨hg,hz⟩))⟩

theorem live_last (P : Network) (i : Vertex) :
    ∃ x ∈ P.all, Live i x ∧ ∀ y ∈ P.users x, ¬ Live i y := by
  let D := P.all.filter (Live i)
  obtain ⟨x,hx,hm⟩ := D.exists_max_image P.rank
    ⟨input i,mem_filter.mpr ⟨P.inp (input_vertex i),input_live i⟩⟩
  obtain ⟨hw,hl⟩ := mem_filter.mp hx
  refine ⟨x,hw,hl,fun y hy he => ?_⟩
  obtain ⟨hg,hu⟩ := Net.mem_users.mp hy
  exact (P.lower hg hu).not_ge (hm y (mem_filter.mpr ⟨P.node hg,he⟩))

end QGCT.Gap
