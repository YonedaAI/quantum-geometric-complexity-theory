module

public import QGCT.Quantum.EchoClear

/-!
# A positive-density set of centers surviving every scheduled exclusion
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

variable {V W I : Type} {r s t H D n q L b k : ℕ}
    {T : Finset ℕ}

open scoped Classical

variable [Fintype V] {G : Venue V 6} {a : V → ℕ} {X Y : I → V}
    {S : Finset I}

theorem Schedule.reserve (p : Schedule a L n q r T) (hT : T.card = q) (hq : 0 < q)
    (G : Venue V 6) (hX : Function.Injective X) (hS : n ≤ 44*S.card) :
    ∃ S' ⊆ S, n ≤ 60*S'.card ∧ Clear G X a L r T S' := by
  let E := erring G X a L r T S
  let F := T.biUnion E
  have he : 200*F.card ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [← mul_assoc,mul_comm q]
    have hs := sum_le_sum (s:=T) fun t ht => p.few G hX S ht
    rw [← mul_sum,sum_const,smul_eq_mul,hT] at hs
    exact (Nat.mul_le_mul_left _ card_biUnion_le).trans hs
  refine ⟨S \ F,sdiff_subset,?_,?_⟩
  · have hs : S ⊆ S \ F ∪ F := by
      intro i hi
      by_cases h : i ∈ F
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
    have := (card_le_card hs).trans (card_union_le _ _)
    omega
  intro t ht i hi v hv
  by_contra hn
  exact (mem_sdiff.mp hi).2
    (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,v,hv,hn⟩⟩)

omit [Fintype V] in
lemma Clear.subset {S' : Finset I} (p : Clear G X a L r T S) (h : S' ⊆ S) :
    Clear G X a L r T S' :=
  fun _ ht _ hi => p _ ht _ (h hi)

omit [Fintype V] in
lemma Venue.extend (G : Venue V 6) {u v w : V}
    (h : u ∈ G.ball v s) (e : w ∈ G.ball u t) : w ∈ G.ball v (s+t) := by
  induction t generalizing w with
  | zero => simpa [mem_singleton.mp e] using h
  | succ t ih =>
    obtain ⟨x,hx,hw⟩ := mem_biUnion.mp e
    exact mem_biUnion.mpr ⟨x,ih hx,hw⟩

end QGCT.Quantum.Echo
