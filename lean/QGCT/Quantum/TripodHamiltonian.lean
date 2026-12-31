module

public import QGCT.Quantum.TripodCover

/-!
# A finite bound for unrestricted directed Hamiltonicity

The auxiliary parameter k is arbitrary above 41. Letting it grow gives the limiting lower coefficient 654/216. The specialization to k = 10^12 yields 3 + 1/37.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical


open QGCT.Quantum.Frontier
open QGCT.Quantum.Promised (simultaneous slack)

open QGCT.Quantum.Escape (cut large_bound)

private lemma arithmetic {M N G S P q n H U T : ℕ} (hm : k ≤ m)
    (hm' : k*m ≤ M) (he : N+m=M) (hh : k*H ≤ M)
    (h₀ : 30*N ≤ 8*G+30*S+208*P+54*n+8*(U+T)+304*m+332)
    (h₁ : S ≤ 5*q+H)
    (h₂ : 3*k*N+k*(P+q) ≤ (k+55512)*G+196*N)
    (h₂' : 3*k*N+k*(P+n) ≤ (k+55512)*G+196*N)
    (h₃ : k*U ≤ 2*G) (h₄ : k*T ≤ G) :
    654*k*M ≤ (216*k+11546520)*G+42088*M := by
  have h₀' : 30*N ≤ 8*G+154*(P+q)+54*(P+n)+30*H+8*(U+T)+304*m+332 := by omega
  have hm'' : m ≤ M := by omega
  linarith only [hm,hm',hm'',he,hh,Nat.mul_le_mul_left k h₀',h₂,h₂',h₃,h₄,
    congrArg (fun r => k*r) he]

theorem rigid_size (f : Rigid A) (ha : Pruned A) (hs : ∀ p ∈ A, Tied p)
    (hk : 42 ≤ k) (hm : Escape.cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    654*k*(m*m) ≤ (216*k+11546520)*C.size+42088*(m*m) := by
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
  obtain ⟨n,hh',hn⟩ := bound f hc hs' ha hs hp ((Nat.le_add_left _ _).trans h₃)
    (Nat.le_sub_one_of_lt ((Nat.le_add_left _ _).trans h₂)) (by omega)
  exact arithmetic h₄ (Nat.mul_le_mul_right m h₄) he ho
    (P:=A.card+(extra A).card+(leftovers A).card) (n:=n) (by omega) hq hh hn
    (large_bound C k) hcut

theorem all_circuits (hk : 42 ≤ k) (hm : Escape.cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    654*k*(m*m) ≤ (216*k+11546520)*C.size+42088*(m*m) := by
  obtain ⟨G,he,hg,hn⟩ := normal_exists C hc
  obtain ⟨A,ha,hs,hp⟩ := pruned_exists G (arcInputs m)
  have f : Rigid A := ⟨⟨ha,hn⟩,asymmetric_hc (by unfold Escape.cutoff Promised.cutoff at hm;omega) hg⟩
  rw [← he]
  exact rigid_size f hp hs hk hm hg


theorem minimum (hk : 42 ≤ k) (hm : Escape.cutoff k ≤ m) :
    654*k*(m*m) ≤ (216*k+11546520)*
      complexity interpretation (single (directedHamiltonian m))+42088*(m*m) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I:=interpretation) (f:=single (directedHamiltonian m))
  rw [← hs]
  exact all_circuits hk hm hc

theorem explicit (hk : k = 1000000000000) (hm : Escape.cutoff k ≤ m) :
    (3*37+1)*(m*m) ≤
      37*complexity interpretation (single (directedHamiltonian m)) := by
  have := minimum (by omega) hm
  subst k
  omega

end QGCT.Quantum.Tripod
