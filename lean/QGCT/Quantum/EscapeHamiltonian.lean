module

public import QGCT.Quantum.EscapeCount

/-!
# The unrestricted bound from escape through controlled regions
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Promised (simultaneous slack)

/-- A sufficient finite threshold. -/
def cutoff (k : ℕ) := Promised.cutoff k + (2*(k+1)^k+3)

private lemma arithmetic {M N G S P q H U T : ℕ} (hm : k ≤ m) (hk : k = 1000000000000)
    (hm' : k*m ≤ M) (he : N+m=M) (hh : k*H ≤ M)
    (h₀ : 22*N ≤ 6*G+22*S+164*P+6*(U+T)+176*m+236)
    (h₁ : S ≤ 5*q+H)
    (h₂ : 3*k*N+k*(P+q) ≤ (k+55512)*G+196*N)
    (h₃ : k*U ≤ 2*G) (h₄ : k*T ≤ G) :
    (3*43+1)*M ≤ 43*G := by
  have h₀' : 22*N ≤ 6*G+164*(P+q)+22*H+6*(U+T)+176*m+236 := by omega
  subst k
  linarith only [hm,hm',he,hh,h₀',h₂,h₃,h₄]

theorem rigid_size (f : Rigid A) (hs : ∀ p ∈ A, Tied p)
    (hk : k = 1000000000000) (hm : cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (3*43+1)*(m*m) ≤ 43*C.size := by
  unfold cutoff at hm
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
  exact arithmetic h₄ hk (Nat.mul_le_mul_right m h₄) he ho
    (structure_count f (by omega) hc hs hs') hq hh (large_bound C k) hcut

theorem all_circuits (hk : k = 1000000000000) (hm : cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (3*43+1)*(m*m) ≤ 43*C.size := by
  obtain ⟨G,he,hg,hn⟩ := normal_exists C hc
  obtain ⟨A,ha,hs⟩ := tied_exists G (arcInputs m)
  have f : Rigid A := ⟨⟨ha,hn⟩,asymmetric_hc (by unfold cutoff Promised.cutoff at hm;omega) hg⟩
  rw [← he]
  exact rigid_size f hs hk hm hg

theorem minimum (hk : k = 1000000000000) (hm : cutoff k ≤ m) :
    (3*43+1)*(m*m) ≤
      43*complexity interpretation (single (directedHamiltonian m)) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I:=interpretation) (f:=single (directedHamiltonian m))
  rw [← hs]
  exact all_circuits hk hm hc


end QGCT.Quantum.Escape
