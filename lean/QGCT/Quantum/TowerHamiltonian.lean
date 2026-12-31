module

public import QGCT.Quantum.TowerIterate

/-!
# A finite seven-halves estimate for directed Hamiltonicity
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
    {i : Fin (m*m)} {S X : Finset (Fin (m*m))} {h : Fin C.size}
    {F : Finset (Fin m)}
    {π : BitString (m*m) → Prop} {f : Fin (m*m) → Fin C.size}

open scoped Classical

variable {D : Frame C (allowed F) π} {J p : ℕ}

/-- A finite cutoff. Its value is used symbolically. -/
def cutoff (k : ℕ) :=
  let J := radius k (2*k) k 2
  2*(J+12) + k*(k+1)*(J+1) + 2*k + 8

lemma all_arcs : allowed (univ : Finset (Fin m)) = arcInputs m := by
  ext i
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp [allowed,loops,arcInputs,edge,eq_comm]

theorem all_circuits (hk : 1 ≤ k) (hm : cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    21*k*(m*m) ≤ (6*k+300064)*C.size + 45021*(m*m) := by
  let J := radius k (2*k) k 2
  change 2*(J+12) + k*(k+1)*(J+1) + 2*k + 8 ≤ m at hm
  have hA : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4*3) (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨o,ho⟩ := Unbranched.output_gate hc (hamiltonian_resilient (by omega)) hA
  let G := start (allowed univ) o ho
  have hg : G.active = arcInputs m := all_arcs
  have hs : Available G ∅ (2*k) k 2 J := by
    refine ⟨base (by omega),?_,by simp,?_,start_standard ho,
      fun _ => empty_subset _,fun _ => by simp [G,start,ofChart,Guard.initial],
      bounded_ofChart _ _,le_rfl⟩
    · rw [card_univ,Fintype.card_fin]
      exact stock_start hk (by omega)
    rw [hg]
    intro i hi
    refine mem_inter.mpr ⟨hi,?_⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    simp [internal_iff]
  have h := iterate hc hk (by omega : 1 ≤ 2*k) (by omega) hs
    (show enough m k k J from ⟨by omega,by omega⟩)
  have h₁ := (card_le_card G.mass_live).trans G.live_le
  have h₂ := Nat.mul_le_mul_right m (show k ≤ m by omega)
  have h₃ : m*(m-1)+m=m*m := by
    rw [← show m*(m-1+1)=m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
  unfold surcharge at h
  rw [hg,card_arcInputs] at h
  apply le_of_mul_le_mul_left _ (show 0 < k from hk)
  linarith only [h,Nat.mul_le_mul_left (6*k*k+64*k) h₁,Nat.mul_le_mul_left k h₂,
    congrArg (k*k*·) h₃]

theorem minimum (hk : 1 ≤ k) (hm : cutoff k ≤ m) :
    21*k*(m*m) ≤ (6*k+300064)*
      complexity interpretation (single (directedHamiltonian m)) + 45021*(m*m) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I:=interpretation) (f:=single (directedHamiltonian m))
  rw [← hs]
  exact all_circuits hk hm hc

theorem explicit (hk : k = 1000000000000) (hm : cutoff k ≤ m) :
    349*(m*m) ≤ 100*complexity interpretation (single (directedHamiltonian m)) := by
  have := minimum (by omega) hm
  subst k
  omega

end QGCT.Quantum.Residual.Tower
