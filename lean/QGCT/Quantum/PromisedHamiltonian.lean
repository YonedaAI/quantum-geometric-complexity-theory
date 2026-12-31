module

public import QGCT.Quantum.PromisedTransmit

/-!
# An unrestricted coefficient of 3 + 1/150
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Promised

open QGCT.BooleanSemantics QGCT.Quantum.Scope QGCT.Quantum.Guard
open QGCT.Quantum.Guard.Chart QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut

variable {m k : ℕ} {C : Circuit signature (m*m) 1} {P : BitString (m*m) → Prop}
  {z : BitString (m*m)} {T : Finset (Fin (m*m))} {H : Finset (Fin C.size)}

open QGCT.Quantum.Localize QGCT.Quantum.Frontier

variable {A : Finset (Gain C (arcInputs m))} {g : Fin C.size}

def cutoff (k : ℕ) :=
  k + (12*depth k+30) + (Localize.margin k+1) + 21*(reserveCount k+3) + k*(16*reserveCount k+9)

private lemma arithmetic {M N G U S P q H : ℕ} (hm : k ≤ m) (hk : k = 1000000000000)
    (hm' : k*m ≤ M) (he : N+m=M) (hh : k*H ≤ M)
    (h₀ : 10*N+10*U ≤ 3*G+10*S+146*P+80*m+120)
    (h₁ : S ≤ 5*q+H)
    (h₂ : 3*k*N+k*(P+q) ≤ (k+55512)*G+196*N) :
    (3*150+1)*M ≤ 150*G := by
  have h₀' : 10*N ≤ 3*G+146*(P+q)+10*H+80*m+120 := by omega
  subst k
  linarith only [hm,hm',he,hh,h₀',h₂]

theorem rigid_size (f : Rigid A) (hs : ∀ p ∈ A, Capped p)
    (hk : k = 1000000000000) (hm : cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (3*150+1)*(m*m) ≤ 150*C.size := by
  unfold cutoff at hm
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

theorem all_circuits (hk : k = 1000000000000) (hm : cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (3*150+1)*(m*m) ≤ 150*C.size := by
  obtain ⟨G,he,hg,hn⟩ := normal_exists C hc
  obtain ⟨A,ha,hs⟩ := capped_exists G (arcInputs m)
  have f : Rigid A := ⟨⟨ha,hn⟩,asymmetric_hc (by unfold cutoff at hm;omega) hg⟩
  rw [← he]
  exact rigid_size f hs hk hm hg

theorem minimum (hk : k = 1000000000000) (hm : cutoff k ≤ m) :
    (3*150+1)*(m*m) ≤
      150*complexity interpretation (single (directedHamiltonian m)) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I:=interpretation) (f:=single (directedHamiltonian m))
  rw [← hs]
  exact all_circuits hk hm hc

end QGCT.Quantum.Promised
