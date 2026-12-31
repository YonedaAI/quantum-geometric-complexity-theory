module

public import QGCT.Quantum.PairedPayment

/-!
# Charging at least half of the shared stems together with the packing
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

open QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.PinCut (handled)

variable (f : Rigid A) (hm : 30 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))

open QGCT.Quantum.Promised (depth)

include f

theorem choose (D : Sharing A) : ∃ S ⊆ handled A,
    (handled A).card ≤ 2*S.card ∧ Set.InjOn D.after ↑S := by
  let E := (handled A).image D.after
  have hs : (handled A).card ≤ 2*E.card := by
    have hu : (handled A).card ≤ (E.biUnion fun h => slots C (directSet A) h).card := by
      refine card_le_card_of_injOn D.share ?_ ?_
      · intro i hi
        exact mem_biUnion.mpr ⟨D.after i,mem_image_of_mem _ hi,mem_filter.mpr
          ⟨mem_first.mpr ⟨_,D.selected_key _ hi,(D.branch _ hi).1⟩,(D.next _ hi).2⟩⟩
      intro i hi j hj he
      exact D.inj hi hj ((independent f).distinct _ (D.selected_key _ hi) _ (D.selected_key _ hj)
        _ (D.branch _ hi).1 (he.symm ▸ (D.branch _ hj).1))
    exact hu.trans (card_biUnion_le.trans ((sum_le_sum fun h _ =>
      slot_bound (C:=C) (directSet A) h).trans_eq (by simp [mul_comm])))
  by_cases h : (handled A).Nonempty
  swap
  · exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp h],by simp⟩
  let : Nonempty (Fin (m*m)) := ⟨h.choose⟩
  choose! v hv he using fun g (hg : g ∈ E) => mem_image.mp hg
  refine ⟨E.image v,image_subset_iff.mpr hv,?_,?_⟩
  · rw [card_image_of_injOn (show Set.InjOn v ↑E from
      fun i hi j hj e => (he _ hi).symm.trans ((congrArg _ e).trans (he _ hj)))]
    exact hs
  intro i hi j hj e
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  exact congrArg v ((he _ hp).symm.trans (e.trans (he _ hq)))

include hm hc in
theorem handled_count (hk : 0 < k)
    (hp : 12*depth k+30 ≤ m) (hm' : Localize.margin k ≤ m-1) :
    2*(3*k*(m*(m-1))+k*A.card)+k*(handled A).card ≤
      2*((k+55512)*C.size+196*(m*(m-1))+k*reserve k m) := by
  obtain ⟨D⟩ := sharing f hm hc
  obtain ⟨S,hs,hu,hi⟩ := Paired.choose f D
  have hh := batch _ f.toPack (D.funded f hs hi) hk hp hm' hc
  linarith only [hh,Nat.mul_le_mul_left k hu]

end QGCT.Quantum.Paired
