module

public import QGCT.Quantum.GroveStructure

/-!
# A limiting coefficient of ninety-seven over thirty-two

Twenty-two copies of the single-reader charge and nine of the
component charge cover the original packing. Their error terms vanish
as the number of parallel rounds tends to infinity.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Grove

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Promised (simultaneous slack)

open QGCT.Quantum.Escape (cut large_bound)
open QGCT.Quantum.Frontier

private lemma arithmetic {M N G S P J V q n H U T F : ℕ} (hm : k ≤ m)
    (hm' : k*m ≤ M) (he : N+m=M) (hh : k*H ≤ M)
    (h₀ : 4*k*N ≤ (k+1)*G+k*(4*S+31*P+11*J+6*V+U+T+F+32*m+43))
    (h₁ : S ≤ 5*q+H)
    (h₂ : 3*k*N+k*(P+J+V+q) ≤ (k+55512)*G+196*N)
    (h₃ : k*U ≤ 2*G) (h₄ : k*T ≤ G)
    (h₅ : F ≤ 9*n)
    (h₆ : 3*k*N+k*(P+V+n) ≤ (k+3084)*G+196*N) :
    97*k*M ≤ (32*k+1249024)*G+6252*M := by
  have h₇ : 4*S+31*P+11*J+6*V+U+T+F+32*m+43 ≤
      22*(P+J+V+q)+9*(P+V+n)+U+T+4*H+32*m+43 := by omega
  have hm'' : m ≤ M := by omega
  linarith only [hm,hm',he,hh,h₀,h₂,h₃,h₄,h₆,hm'',Nat.mul_le_mul_left k h₇,congrArg (k*·) he]

theorem rigid_size (f : Rigid A) (hs : ∀ p ∈ A, Tied p)
    (hk : 42 ≤ k) (hm : cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    97*k*(m*m) ≤ (32*k+1249024)*C.size+6252*(m*m) := by
  have hcutoff := hm
  have he₀ : Escape.cutoff k ≤ m := by unfold cutoff at hm;omega
  replace hm := he₀
  unfold Escape.cutoff at hm
  have cap := (Nat.le_add_left _ _).trans hm
  replace hm := (Nat.le_add_right _ _).trans hm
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
  obtain ⟨t,ht,hcut⟩ := cut A hp
  have hs' : 2*(k+1)^t+2 < m := by
    have := Nat.pow_le_pow_right (show 0 < k+1 by omega) ht.le
    omega
  obtain ⟨n,hterm,hb⟩ := batch f hc hs' (by omega) hcutoff
  exact arithmetic h₄ (Nat.mul_le_mul_right m h₄) he ho
    (structure_count f (by omega) hc hs hs') hq hh (large_bound C k) hcut hterm hb

theorem all_circuits (hk : 42 ≤ k) (hm : cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    97*k*(m*m) ≤ (32*k+1249024)*C.size+6252*(m*m) := by
  obtain ⟨G,he,hg,hn⟩ := normal_exists C hc
  obtain ⟨A,ha,hs⟩ := tied_exists G (arcInputs m)
  have f : Rigid A := ⟨⟨ha,hn⟩,asymmetric_hc (by unfold cutoff Escape.cutoff Promised.cutoff at hm;omega) hg⟩
  rw [← he]
  exact rigid_size f hs hk hm hg

theorem minimum (hk : 42 ≤ k) (hm : cutoff k ≤ m) :
    97*k*(m*m) ≤ (32*k+1249024)*
      complexity interpretation (single (directedHamiltonian m))+6252*(m*m) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I:=interpretation) (f:=single (directedHamiltonian m))
  rw [← hs]
  exact all_circuits hk hm hc



theorem explicit (hk : k = 1000000000000) (hm : cutoff k ≤ m) :
    (3*33+1)*(m*m) ≤
      33*complexity interpretation (single (directedHamiltonian m)) := by
  have := minimum (by omega) hm
  subst k
  omega

end QGCT.Quantum.Grove
