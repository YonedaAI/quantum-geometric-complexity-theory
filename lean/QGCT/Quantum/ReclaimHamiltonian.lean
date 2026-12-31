module

public import QGCT.Quantum.ReclaimSlots

/-!
# Reclaiming gate costs for an unrestricted coefficient above 3.01
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Reclaim

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Ports
open QGCT.Quantum.Promised (omitted Tags)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {i j l : Fin (m*m)}
  {g h r s : Fin C.size} {w : Wire (m*m) C.size}

open QGCT.Quantum.Promised (clean simultaneous slack)

theorem structure_count (f : Rigid A) (ht : ∀ p ∈ A, Tied p)
    (hm : 30 ≤ m) (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    10*(m*(m-1)) ≤ 3*C.size+10*(clean A).card+
      95*(A.card+(extra A).card+(leftovers A).card)+80*m+112 := by
  let S := selected A ∪ clean A
  let T := Brief.fused C (arcInputs m) 3
  have he : (arcInputs m).card ≤ (omitted A).card+(S ∪ used A ∪ T).card :=
    card_le_card_sdiff_add_card
  rw [card_arcInputs] at he
  have hb : S.card ≤ (selected A).card+(clean A).card := card_union_le _ _
  have hf : T.card ≤ 8*m+2^3 := Brief.hamiltonian_fused hm hc 3
  have := card_union_le S (used A)
  have := card_union_le (S ∪ used A) T
  have := price f hm hc
  have := omissions hm hc f
  have := incoming_count A
  have := Reclaim.exposure f.toPack ht
  have := f.bounds
  omega

private lemma arithmetic {M N G S P q H : ℕ} (hm : k ≤ m) (hk : k = 1000000000000)
    (hm' : k*m ≤ M) (he : N+m=M) (hh : k*H ≤ M)
    (h₀ : 10*N ≤ 3*G+10*S+95*P+80*m+112)
    (h₁ : S ≤ 5*q+H)
    (h₂ : 3*k*N+k*(P+q) ≤ (k+55512)*G+196*N) :
    (3*99+1)*M ≤ 99*G := by
  have h₀' : 10*N ≤ 3*G+95*(P+q)+10*H+80*m+112 := by omega
  subst k
  linarith only [hm,hm',he,hh,h₀',h₂]

theorem rigid_size (f : Rigid A) (hs : ∀ p ∈ A, Tied p)
    (hk : k = 1000000000000) (hm : Promised.cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (3*99+1)*(m*m) ≤ 99*C.size := by
  unfold Promised.cutoff at hm
  have h₀ := (Nat.le_add_left _ _).trans hm
  have h₁ := (Nat.le_add_right _ _).trans hm
  have h₂ := (Nat.le_add_right _ _).trans h₁
  have h₃ := (Nat.le_add_right _ _).trans h₂
  have h₄ := (Nat.le_add_right _ _).trans h₃
  have hp : 0 < k := by omega
  have he : m*(m-1)+m=m*m := by
    rw [← show m*(m-1+1)=m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
  have ho : k*slack k m ≤ m*m := by
    refine le_trans ?_ (Nat.mul_le_mul_right m h₀)
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    unfold slack
    linarith only [show 1 ≤ m by omega]
  obtain ⟨q,hq,hh⟩ := simultaneous f.toPack hp ((Nat.le_add_left _ _).trans h₃)
    (Nat.le_sub_one_of_lt ((Nat.le_add_left _ _).trans h₂)) ((Nat.le_add_left _ _).trans h₁) hc
  exact arithmetic h₄ hk (Nat.mul_le_mul_right m h₄) he ho (structure_count f hs (by omega) hc)
    hq hh

theorem all_circuits (hk : k = 1000000000000) (hm : Promised.cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (3*99+1)*(m*m) ≤ 99*C.size := by
  obtain ⟨G,he,hg,hn⟩ := normal_exists C hc
  obtain ⟨A,ha,hs⟩ := tied_exists G (arcInputs m)
  have f : Rigid A := ⟨⟨ha,hn⟩,asymmetric_hc (by unfold Promised.cutoff at hm;omega) hg⟩
  rw [← he]
  exact rigid_size f hs hk hm hg

theorem minimum (hk : k = 1000000000000) (hm : Promised.cutoff k ≤ m) :
    (3*99+1)*(m*m) ≤
      99*complexity interpretation (single (directedHamiltonian m)) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I:=interpretation) (f:=single (directedHamiltonian m))
  rw [← hs]
  exact all_circuits hk hm hc

end QGCT.Quantum.Reclaim
