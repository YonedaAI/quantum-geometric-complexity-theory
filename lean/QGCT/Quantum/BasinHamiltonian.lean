module

public import QGCT.Quantum.BasinStructure

/-!
# The six-unit bound for unrestricted shared circuits

Combine the local transmission charge with the bounded-component
charge. Both include the entire original maximal packing. This gives
limiting coefficient 1042 / 344 = 3 + 5 / 172.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Basin

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical


open QGCT.Quantum.Frontier
open QGCT.Quantum.Tripod (Pruned pruned_exists)

open QGCT.Quantum.Escape (cut large_bound)

private lemma arithmetic {M N G S P n H U T : ℕ} (hm : k ≤ m)
    (hm' : k*m ≤ M) (he : N+m=M) (hh : k*H ≤ M)
    (h₀ : 46*N ≤ 12*G+46*S+332*P+234*n+12*(U+T)+464*m+512)
    (h₂ : 3*k*N+k*(P+S) ≤ (k+55512)*G+196*N+k*H)
    (h₂' : 3*k*N+k*(P+n) ≤ (k+55512)*G+196*N)
    (h₃ : k*U ≤ 2*G) (h₄ : k*T ≤ G) :
    1042*k*M ≤ (344*k+18430020)*G+67188*M := by
  have h₀' : 46*N ≤ 12*G+98*(P+S)+234*(P+n)+12*(U+T)+464*m+512 := by omega
  have hm'' : m ≤ M := by omega
  linarith only [hm,hm',hm'',he,hh,Nat.mul_le_mul_left k h₀',h₂,h₂',h₃,h₄,
    congrArg (fun r => k*r) he]

theorem rigid_size (f : Rigid A) (ha : Pruned A) (hs : ∀ p ∈ A, Tied p)
    (hk : 42 ≤ k) (hm : Escape.cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    1042*k*(m*m) ≤ (344*k+18430020)*C.size+67188*(m*m) := by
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
  have ho : k*Beacon.late k m ≤ m*m := by
    refine le_trans ?_ (Nat.mul_le_mul_right m h₀)
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    unfold Beacon.late
    nlinarith [show 1 ≤ m by omega]
  have hh := Beacon.clean_count f.toPack hp ((Nat.le_add_left _ _).trans h₃)
    (Nat.le_sub_one_of_lt ((Nat.le_add_left _ _).trans h₂)) hc
  obtain ⟨t,ht,hcut⟩ := cut A hp
  have hs' : 2*(k+1)^t+2 < m := by
    have := Nat.pow_le_pow_right (show 0 < k+1 by omega) ht.le
    omega
  obtain ⟨n,hh',hn⟩ := bound f hc hs' ha hs hp ((Nat.le_add_left _ _).trans h₃)
    (Nat.le_sub_one_of_lt ((Nat.le_add_left _ _).trans h₂)) (by omega)
  exact arithmetic h₄ (Nat.mul_le_mul_right m h₄) he ho
    (P:=A.card+(extra A).card+(leftovers A).card) (n:=n) (by omega) hh hn
    (large_bound C k) hcut

theorem all_circuits (hk : 42 ≤ k) (hm : Escape.cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    1042*k*(m*m) ≤ (344*k+18430020)*C.size+67188*(m*m) := by
  obtain ⟨G,he,hg,hn⟩ := normal_exists C hc
  obtain ⟨A,ha,hs,hp⟩ := pruned_exists G (arcInputs m)
  have f : Rigid A := ⟨⟨ha,hn⟩,asymmetric_hc (by unfold Escape.cutoff Promised.cutoff at hm;omega) hg⟩
  rw [← he]
  exact rigid_size f hp hs hk hm hg


theorem minimum (hk : 42 ≤ k) (hm : Escape.cutoff k ≤ m) :
    1042*k*(m*m) ≤ (344*k+18430020)*
      complexity interpretation (single (directedHamiltonian m))+67188*(m*m) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I:=interpretation) (f:=single (directedHamiltonian m))
  rw [← hs]
  exact all_circuits hk hm hc

theorem explicit (hk : k = 1000000000000) (hm : Escape.cutoff k ≤ m) :
    (3*35+1)*(m*m) ≤
      35*complexity interpretation (single (directedHamiltonian m)) := by
  have := minimum (by omega) hm
  subst k
  omega


end QGCT.Quantum.Basin
