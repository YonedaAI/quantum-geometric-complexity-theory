module

public import QGCT.Quantum.BridgeCluster

/-!
# A cubic gain from a positive density of binary single readers

Use about three tenths of the first gates for data and the rest for
addressing. A pair of residue classes contains enough data to pay a
surcharge, while its vertex set is small enough to leave the late
addresses programmable.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Components QGCT.Quantum.Shield

namespace QGCT.Quantum.Bridge

variable {m k q : ℕ} {G : Circuit signature (m*m) 1} {S : Finset (Fin (m*m))}

private lemma groups (R : Readers G S) (hi : Function.Injective R.marker)
    (hq : 0 < q) (hs : 100 ≤ S.card) (hd : m*m ≤ q*S.card)
    (hm : 100*(6*q)*(capacity (cost k)+2) ≤ m) :
    ∃ W ⊆ S, m*m ≤ 125*q^3*W.card ∧ ∃ L ⊆ S, Early R W L ∧ ∃ B,
      W ⊆ internal B ∧ 2*(B.card+capacity (cost k))*m < L.card := by
  have hinj : Set.InjOn (filteredGate R) ↑S := by
    intro i hi' j hj' he
    change i ∈ S at hi'
    change j ∈ S at hj'
    rw [filteredGate_in _ _ hi',filteredGate_in _ _ hj'] at he
    exact congrArg Subtype.val (hi (Fin.ext he))
  obtain ⟨A,hA,hc,ht⟩ := ordered_cut S (filteredGate R) hinj (3*S.card/10) (by omega)
  let L := S \ A
  have hc' : L.card + A.card = S.card := card_sdiff_add_card_eq_card hA
  have h₁ : 29*S.card ≤ 100*A.card := by omega
  have h₂ : 7*S.card ≤ 10*L.card := by omega
  obtain ⟨W,hw,hcW,B,hb,hB⟩ := cluster A (show 0 < 6*q by omega)
  refine ⟨W,hw.trans hA,?_,L,sdiff_subset,fun i h => ht i (hw h),B,hB,?_⟩
  · linarith only [hd,Nat.mul_le_mul_left q h₁,Nat.mul_le_mul_left q hcW,
      Nat.zero_le (q^3*W.card)]
  have hp : 100*(6*q)*(B.card+capacity (cost k)) ≤ 201*m := by
    linarith only [hm,hb]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 100*(6*q) by omega)
  have hm' : 0 < m := by linarith only [hm,hq,Nat.zero_le (q*capacity (cost k))]
  linarith only [Nat.mul_le_mul_right m hp,hd,Nat.mul_le_mul_left q h₂,Nat.mul_pos hm' hm']

def rounds (q : ℕ) := 12500000*q^3

def minimumOrder (q : ℕ) :=
  let k := rounds q
  k + (12*cost k+30) + threshold k + 100*(6*q)*(capacity (cost k)+2)

private lemma arithmetic {w g : ℕ} (hq : 0 < q) (hm : rounds q ≤ m)
    (hw : m*m ≤ 125*q^3*w)
    (h : 3*rounds q*(m*(m-1))+(rounds q+257)*w ≤
      (rounds q+257)*(g+2)+196*(m*(m-1))) :
    (3*(128*q^3)+1)*(m*m) ≤ 128*q^3*g := by
  have hq' : 1 ≤ q^3 := Nat.one_le_pow _ _ hq
  have hm' : 1000 ≤ m := by unfold rounds at hm;omega
  have he : m*(m-1)+m = m*m := by
    rw [← show m*(m-1+1) = m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
  have h₀ : 100000*(m*m) ≤ rounds q*w := by
    unfold rounds
    linarith only [hw]
  have h₁ : (3*(rounds q+257)+99000)*(m*m) ≤ (rounds q+257)*g := by
    linarith only [h,h₀,he,congrArg (fun a => rounds q*a) he,hm,hm',
      Nat.mul_le_mul_right m hm,Nat.mul_le_mul_right m hm',Nat.zero_le w,Nat.zero_le m]
  have h₂ : rounds q+257 ≤ 128*q^3*99000 := by unfold rounds;omega
  apply le_of_mul_le_mul_left _ (show 0 < rounds q+257 by omega)
  linarith only [Nat.mul_le_mul_right (m*m) h₂,Nat.mul_le_mul_left (128*q^3) h₁]

theorem dense (hq : 0 < q) (hm : minimumOrder q ≤ m)
    (hc : G.Computes interpretation (single (directedHamiltonian m)))
    (R : Readers G S) (hS : S ⊆ arcInputs m)
    (hb : ∀ i, Binary (G.program.lines (R.marker i)).op) (hd : m*m ≤ q*S.card) :
    (3*(128*q^3)+1)*(m*m) ≤ 128*q^3*G.size := by
  let k := rounds q
  change k + (12*cost k+30) + threshold k + 100*(6*q)*(capacity (cost k)+2) ≤ m at hm
  have hk : 0 < k := by unfold k rounds; positivity
  have hq' : 100*q ≤ k := by
    have := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) q
    unfold k rounds
    omega
  have hs : 100 ≤ S.card := by
    apply le_of_mul_le_mul_left _ hq
    exact (show q*100 ≤ m*m by nlinarith [show k ≤ m by omega]).trans hd
  have hr : Resilient (directedHamiltonian m) S 1 :=
    fun i hi => hamiltonian_resilient (by omega) i (hS hi)
  have hi := R.marker_injective hc hr (by omega)
  obtain ⟨W,hw,hw',L,hL,ht,B,hB,hl⟩ := groups (k:=k) R hi hq hs hd (by omega)
  have hh := charge hk (by omega) (by omega) hc R hS (by omega) hb hw hB hL ht hl
  exact arithmetic hq (by change k ≤ m;omega) hw' hh

end QGCT.Quantum.Bridge
