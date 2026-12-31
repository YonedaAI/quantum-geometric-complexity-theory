module

public import QGCT.Quantum.PulsePairs

/-!
# A linear supply of labels in a controlled number of classes
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Pulse

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {n r s t h : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g : Fin C.size} {w : Wire n C.size} {x y : BitString n}
    {A B : Finset (Fin n)}

open scoped Classical

variable {J : Type} [Fintype J] {f : BooleanFunction n} {T : Test f J}
    {S : Finset J} {a b : J → Bool}

def loops (C : Circuit signature n 1) (T : Test f J) (r : ℕ) :=
  univ.filter fun i => (T.left i,T.right i) ∈ short C r

theorem palette {b : ℕ} (hb : 0 < b) (h : 8*(C.size*4^r) ≤ b*Fintype.card J)
    (hr : Function.Injective T.right) (hm : 4*(loops C T r).card ≤ Fintype.card J) :
    ∃ S : Finset J, Fintype.card J ≤ 2*S.card ∧ Palette C T r b S := by
  let D := conflicts C T r
  let F := univ.filter fun i => b ≤ (neighbors D i).card
  have hF : b*F.card ≤ 2*(C.size*4^r) := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    have hd : ∑ i ∈ F, b ≤ ∑ i, (neighbors D i).card :=
      (sum_le_sum (s:=F) fun _ hi => (mem_filter.mp hi).2).trans
        (sum_le_sum_of_subset (subset_univ _))
    exact hd.trans ((total D).trans (Nat.mul_le_mul_left _ (conflict_count C T r hr)))
  have he : 4*F.card ≤ Fintype.card J := by
    apply Nat.le_of_mul_le_mul_left _ hb
    linarith only [hF,h]
  let S := (F ∪ loops C T r)ᶜ
  have hf (i) (hi : i ∈ S) : (neighbors D i).card < b := by
    exact lt_of_not_ge fun e => mem_compl.mp hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩))
  obtain ⟨c,hc⟩ := color b hf hb
  refine ⟨S,?_,c,?_⟩
  · have := card_union_le F (loops C T r)
    unfold S
    rw [card_compl]
    omega
  intro j
  apply split_of_no_conflict
  intro i hi k hk
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  by_cases hne : i = k
  · subst k
    exact fun e => mem_compl.mp hi (mem_union_right _
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2⟩))
  exact hc _ hi _ hk hne (hi'.trans hk'.symm)

end QGCT.Quantum.Pulse
