module

public import QGCT.Quantum.PairedFunding

/-!
# Only a linear number of channels need be held in reserve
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

open QGCT.Quantum.Promised (depth)

def reserve (k m : ℕ) := 4*budget (6*depth k+6)*m+1

theorem batch (D : Channels C S) (a : Pack A) (h : D.Funded A) (hk : 0 < k)
    (hm : 12*depth k+30 ≤ m) (hm' : Localize.margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    3*k*(m*(m-1))+k*(A.card+S.card) ≤
      (k+55512)*C.size+196*(m*(m-1))+k*reserve k m := by
  have hinj : Set.InjOn (fun i => (D.signal i).val) ↑S :=
    fun _ hi _ hj he => D.distinct hi hj (Fin.ext he)
  by_cases hlarge : reserve k m < S.card
  swap
  · have hh := Beacon.combine a hk hm hm' hc ∅ (by simp)
      (fun _ => ⟨_,Promised.always hm,by simp⟩)
    rw [card_empty] at hh
    linarith only [hh,Nat.mul_le_mul_left k (le_of_not_gt hlarge),
      Nat.zero_le (k*(extra A).card),Nat.zero_le (k*(leftovers A).card)]
  obtain ⟨W,hw,he,ht⟩ := Bridge.ordered_cut S _ hinj (S.card-reserve k m) (Nat.sub_le _ _)
  have hs : S.card = W.card+reserve k m := by omega
  have hsize : 4*budget (6*depth k+6)*m < (S \ W).card := by
    have := card_sdiff_add_card_eq_card hw
    unfold reserve at *
    omega
  have hu := supply (sdiff_subset.trans D.labels)
    (fun _ hi => D.keys _ (sdiff_subset hi)) (D.inj.mono sdiff_subset)
    (fun _ hi => D.exclusive (sdiff_subset hi)) hsize
  have hh := D.early a h hk hm hm' hc hw sdiff_subset ht hu
  rw [hs]
  linarith only [hh]

end QGCT.Quantum.Paired
