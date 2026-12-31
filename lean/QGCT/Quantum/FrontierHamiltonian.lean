module

public import QGCT.Quantum.FrontierCharge
public import QGCT.Quantum.FrontierSlots

/-!
# A linear lower bound of 3.001 gates per adjacency bit

The external-wire estimate counts the leaves near paid gates. Its
extra term is charged along with the original packing. The slot count
excludes the gates that have already been paid.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus QGCT.Quantum.Localize

namespace QGCT.Quantum.Frontier

open QGCT.BooleanSemantics QGCT.Quantum.Shield
open QGCT.Quantum.Guard.Chart QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

private lemma arithmetic {M N G U S P H : ℕ} (hm : k ≤ m) (hk : k = 1000000000000)
    (hm' : k*m ≤ M) (he : N+m=M) (hh : k*H ≤ M)
    (h₀ : 10*N ≤ 3*G+10*S+80*U+839*P+160)
    (h₁ : 15*k*N+k*S ≤ 5*((k+257)*G+196*N)+k*U+k*H)
    (h₂ : 3*k*N+k*U ≤ (k+257)*G+196*N)
    (h₃ : 3*k*N+k*P ≤ (k+3084)*G+196*N) :
    (3*1000+1)*M ≤ 1000*G := by
  subst k
  linarith only [hm,hm',he,hh,h₀,h₁,h₂,h₃]

theorem structure_count {A : Finset (Gain C (arcInputs m))} (f : Rigid A) :
    10*(m*(m-1)) ≤ 3*C.size+10*(Bridge.singles C).card+80*(Bridge.unary C).card+
      839*(A.card+(extra A).card)+160 := by
  have he : (spent A).card ≤ (obstacle A).card :=
    card_le_card (show spent A ⊆ obstacle A from subset_union_right)
  have := slot_price f
  have := variable_count f.normal A
  have := f.bounds
  omega

theorem rigid_size {A : Finset (Gain C (arcInputs m))} (f : Rigid A)
    (hk : k = 1000000000000) (hm : Localize.cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (3*1000+1)*(m*m) ≤ 1000*C.size := by
  unfold Localize.cutoff at hm
  have h₀ := (Nat.le_add_left _ _).trans hm
  have h₁ := (Nat.le_add_right _ _).trans hm
  have h₂ := (Nat.le_add_right _ _).trans h₁
  have h₃ := (Nat.le_add_right _ _).trans h₂
  have h₄ := (Nat.le_add_right _ _).trans h₃
  have h₅ := (Nat.le_add_right _ _).trans h₄
  have h₆ := (Nat.le_add_right _ _).trans h₅
  have hp : 0 < k := by omega
  have he : m*(m-1)+m=m*m := by
    rw [← show m*(m-1+1)=m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
  have ho : k*overhead k m ≤ m*m := by
    refine le_trans ?_ (Nat.mul_le_mul_right m h₀)
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    unfold overhead
    linarith only [show 1 ≤ m by omega]
  have hv := (Nat.le_add_left _ _).trans h₃
  have ht := (Nat.le_add_left _ _).trans h₄
  have hb := (Nat.le_add_left _ _).trans h₅
  exact arithmetic h₆ hk (Nat.mul_le_mul_right m h₆) he ho (structure_count f)
    (single_charge hp hb ht hv hc) (Bridge.nonbinary hp hb ht hc)
    (Frontier.charge f.toPack hp ((Nat.le_add_left _ _).trans h₂)
      (Nat.le_sub_one_of_lt ((Nat.le_add_left _ _).trans h₁)) hc)

theorem all_circuits (hk : k = 1000000000000) (hm : Localize.cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (3*1000+1)*(m*m) ≤ 1000*C.size := by
  obtain ⟨G,he,hg,hn⟩ := normal_exists C hc
  obtain ⟨A,ha⟩ := full_exists G (arcInputs m)
  have f : Rigid A := ⟨⟨ha,hn⟩,asymmetric_hc (by unfold Localize.cutoff at hm;omega) hg⟩
  rw [← he]
  exact rigid_size f hk hm hg

theorem minimum (hk : k = 1000000000000) (hm : Localize.cutoff k ≤ m) :
    (3*1000+1)*(m*m) ≤
      1000*complexity interpretation (single (directedHamiltonian m)) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I:=interpretation) (f:=single (directedHamiltonian m))
  rw [← hs]
  exact all_circuits hk hm hc

end QGCT.Quantum.Frontier
