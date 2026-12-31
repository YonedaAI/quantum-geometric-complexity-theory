module

public import QGCT.Quantum.PairedCollect

/-!
# Four distinct sites per conditioned channel
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Scope
open QGCT.Quantum.Localize QGCT.Quantum.Frontier
open QGCT.Quantum.Tripod (Preset Redundant)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
    {A : Finset (Gain C (arcInputs m))} {g h : Fin C.size} {i j : Fin (m*m)}
    {T S W L : Finset (Fin (m*m))} {H : Finset (Fin C.size)}
    {x y z : BitString (m*m)} {M : Assignment A}

open scoped Classical

open QGCT.Quantum.Promised (Resolved Rich depth)

namespace Channels

variable (D : Channels C S)

def Funded (A : Finset (Gain C (arcInputs m))) :=
  (∀ i ∈ S, D.key i ∉ used A) ∧
  ∃ B : Fin (m*m) → Finset (Fin C.size),
    (↑S : Set (Fin (m*m))).PairwiseDisjoint B ∧
    ∀ i ∈ S, (B i).card = 4 ∧ ∀ g ∈ B i, OpenGate A g ∧
      (g = D.signal i ∨ ∀ z : BitString (m*m), z (D.key i) = bit C (D.share i) →
        Redundant C z {D.key i} g)

lemma activate (a : Pack A) (h : D.Funded A) (hm : 0 < m) :
    ∃ M : Assignment A, D.armed M.z S := by
  obtain ⟨M⟩ := assignment a ⟨0,Nat.mul_pos hm hm⟩
  let z (j : Fin (m*m)) := if hy : ∃ i ∈ S, D.key i = j then
      bit C (D.share hy.choose) else M.z j
  have hz (j) (hj : j ∈ used A) : z j = M.z j := by
    refine dite_eq_right ?_
    rintro ⟨i,hi,rfl⟩
    exact h.1 i hi hj
  have ha (p) (hp : p ∈ A) : z p.i = p.b ∧ z p.j = p.b := by
    have hs : p.labels ⊆ used A := subset_biUnion_of_mem Gain.labels hp
    rw [hz _ (hs (by simp [Gain.labels])),hz _ (hs (by simp [Gain.labels]))]
    exact M.agree _ hp
  refine ⟨⟨z,ha,M.dummy⟩,?_⟩
  intro i hi
  change z _ = _
  have he : ∃ j ∈ S, D.key j = D.key i := ⟨i,hi,rfl⟩
  rw [show z (D.key i) = _ from dite_eq_left he]
  exact congrArg _ (congrArg D.share (D.inj he.choose_spec.1 hi he.choose_spec.2))

theorem early (a : Pack A) (h : D.Funded A) (hk : 0 < k)
    (hm : 12*depth k+30 ≤ m) (hm' : Localize.margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hw : W ⊆ S) (hl : L ⊆ S)
    (ht : ∀ i ∈ W, ∀ j ∈ L, D.signal i < D.signal j)
    (hs : Supply L D.key (budget (6*depth k+6))) :
    3*k*(m*(m-1))+k*(A.card+W.card) ≤
      (k+55512)*C.size+196*(m*(m-1)) := by
  obtain ⟨M,hM⟩ := D.activate a h (by omega)
  obtain ⟨B,hd,hB⟩ := h.2
  let H := W.biUnion B
  let T := W.image D.key
  have hd' : Disjoint (spent A) H := by
    refine disjoint_right.mpr ?_
    intro g hg
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hg
    exact ((hB _ (hw hi)).2 g e).1.outside
  have hA : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4*3) (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨o,ho⟩ := Unbranched.output_gate hc (hamiltonian_resilient (by omega)) hA
  have hp := rich M.z (by omega : 2 ≤ m) (fun _ hi => D.keys _ (hl hi)) hs
  have hr (g) (hg : g ∈ H) :
      Resolved M.circuit (Enabled L D.key M.z) M.z (pins A T) (addr g 11) := by
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hg
    have hx : D.key i ∈ T := mem_image_of_mem _ hi
    obtain ⟨hg,h⟩ := (hB _ (hw hi)).2 _ e
    rcases h with rfl|h
    · refine from_signal M i (Q:=insert (D.key i) (Beacon.flags i)) ?_ ?_
        (fun _ hp he => D.transmit (hw hi) hc ho hM hl (ht _ hi) hp he)
      · exact insert_subset (mem_union_left _ (mem_union_right _ hx))
          ((Beacon.flags_sub _).trans subset_union_right)
      exact (card_insert_le _ _).trans ((Nat.succ_le_succ (Beacon.flags_size _)).trans
        (by decide))
    exact from_saved M hg (singleton_subset_iff.mpr hx) (by simp) (h _ (hM _ (hw hi)))
  have hb : H.card = W.card*4 := by
    rw [show H = W.biUnion B from rfl,card_biUnion (fun i hi j hj ne => hd (hw hi) (hw hj) ne)]
    exact (sum_congr rfl (fun i hi => (hB _ (hw hi)).1)).trans (by simp)
  have hu : T.card ≤ W.card := card_image_le
  linarith only [collect a hk hm hm' hc hd' M hp hr,congrArg (k*·) hb,Nat.mul_le_mul_left k hu]

end Channels

end QGCT.Quantum.Paired
