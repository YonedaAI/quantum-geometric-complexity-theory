module

public import QGCT.Quantum.CounterEntropySplit

/-!
# A linear number of open pairs before a linear number of new pairs
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.CounterEntropy

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity
open QGCT.Quantum.Nonlinear

variable {n m k t h d : ℕ} {x y : BitString n}

open scoped Classical

open QGCT.Quantum.Counter

def scale (m : ℕ) := m*m/4000

theorem supply (G : Grid m) (hm : 100 ≤ m) :
    ∃ A B : Finset (Labels m), Across G.test A B ∧ 2*scale m < A.card ∧ 2*scale m < B.card := by
  let d := m*(m/16)
  let e := fun i => (early G.test i).val
  let S := univ.filter (gap G.labeling (m/16))
  have hm' : 100*100 ≤ m*m := Nat.mul_le_mul hm hm
  have hn : m*m ≤ 20*d := by
    unfold d
    linarith only [Nat.mul_le_mul_left m (show m ≤ 20*(m/16) by omega)]
  have hk := (dimensions (m:=m) (d:=0) (by omega) (by simp)).1
  have hs : m*m ≤ 44*S.card := by
    have h₁ := many_gaps G.labeling hk
    have h₂ := (sizes (m:=m) (by omega)).2.2
    unfold S
    omega
  have hw (i) (hi : i ∈ S) : Wide G.test d i :=
    wide_of_gap G.labeling G.cyclic (mem_filter.mp hi).2 le_rfl
  obtain ⟨R,hr,hc,he⟩ := bucket e (fun i => (early G.test i).isLt.trans_le hn) S (by omega)
  have hp : Pulse.Paired G.test := Pulse.paired_data G.labeling G.cyclic
  have hi : Function.Injective e := fun _ _ h =>
    early_inj hp (second_inj G.labeling G.σ) (Fin.ext h)
  obtain ⟨A,hA,ha,hb⟩ := first_group (S:=R) (k:=R.card/2) e hi (by omega)
  refine ⟨A,R \ A,?_,by unfold scale;omega,by rw [card_sdiff_of_subset hA];unfold scale;omega⟩
  intro j hj i hi'
  exact ⟨hb _ hi' _ hj,(he i (hA hi') _ (mem_sdiff.mp hj).1).trans_le (hw i (hr (hA hi')))⟩


end QGCT.Quantum.CounterEntropy
