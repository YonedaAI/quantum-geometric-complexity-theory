module

public import QGCT.Quantum.GrovePayment

/-!
# Simultaneous payments for disjoint saturated components

All component label sets are disjoint before the selection. Extend
the original packing assignment by the local leaf values of the
selected components. Every extra payment has a certificate on just
its own component's pins.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Grove

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

open QGCT.Quantum.Tripod (inner open_layer Preset Redundant)
open QGCT.Quantum.Basin (block peaks links piece_sub connected joined
  separate unique same in_layer not_reserved Leaf Owner Core leaves owners rows
  mem_leaves mem_owners rows_core rows_direct leaves_rows)

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

include f hc ht

lemma incompatible (hy : y ∈ terminals A k t) (hz : z ∈ terminals A k t) (ne : y ≠ z) :
    Disjoint (owners A k t y) (owners A k t z) :=
  disjoint_left.mpr fun _ a b =>
    ne (owner_unique f hc ht hy hz (mem_owners.mp a) (mem_owners.mp b))

theorem Choice.batch (D : Choice A k t) {S : Finset (Fin C.size)}
    (hs : S ⊆ terminals A k t) (hd : (↑S : Set (Fin C.size)).PairwiseDisjoint D.payment)
    (dummy : Fin (m*m)) :
    ∃ T H, H.card = 3*T.card+S.card ∧ ∃ M : Localize.Assignment A, Additions M k T H := by
  let T := S.biUnion (owners A k t)
  let H := S.biUnion D.payment
  have hi : (↑S : Set (Fin C.size)).PairwiseDisjoint (owners A k t) :=
    fun _ hx _ hy => incompatible f hc ht (hs hx) (hs hy)
  refine ⟨T,H,?_,?_⟩
  · rw [show H.card = _ from card_biUnion hd,show T.card = _ from card_biUnion hi]
    rw [sum_congr rfl (fun _ e => D.count f hc ht (hs e)),sum_add_distrib,← mul_sum]
    simp
  choose! v hv using fun y hy => D.refundable f hc ht (hs (show y ∈ S from hy))
  obtain ⟨M⟩ := Localize.assignment f.toPack dummy
  let z (i) := if h : ∃ y ∈ S, i ∈ owners A k t y then v h.choose i else M.z i
  have he (i) (e : i ∈ used A) : z i = M.z i :=
    dite_eq_right fun h => (retained (mem_owners.mp h.choose_spec.2).1).free e
  have original (p) (hp : p ∈ A) : z p.i = p.b ∧ z p.j = p.b := by
    have hu := subset_biUnion_of_mem Gain.labels hp
    rw [he p.i (hu (by simp [Gain.labels])),he p.j (hu (by simp [Gain.labels]))]
    exact M.agree p hp
  refine ⟨⟨z,original,dummy⟩,?_,?_⟩
  · intro g hg
    obtain ⟨y,hy,eg⟩ := mem_biUnion.mp hg
    exact D.active f (hs hy) eg
  intro g hg
  obtain ⟨y,hy,eg⟩ := mem_biUnion.mp hg
  have hq : (owners A k t y).card ≤ k := by
    rw [owners_size f hc ht (hs hy)]
    exact (mem_filter.mp (hs hy)).2.2
  refine ⟨_,subset_biUnion_of_mem _ hy,hq,?_⟩
  obtain ⟨w,hw,c,hc⟩ := hv y hy g eg
  refine ⟨w,hw,c,?_⟩
  intro x hx
  apply hc x
  intro i ei
  have e : ∃ y ∈ S, i ∈ owners A k t y := ⟨y,hy,ei⟩
  have h : e.choose = y := Classical.byContradiction fun ne =>
    disjoint_left.mp (hi e.choose_spec.1 hy ne) e.choose_spec.2 ei
  exact (hx i ei).trans ((dite_eq_left e).trans (congrArg (fun y => v y i) h))

theorem batch (hk : 6 ≤ k) (hm : cutoff k ≤ m) :
    ∃ n, (terminals A k t).card ≤ 9*n ∧
      3*k*(m*(m-1))+k*(A.card+(leftovers A).card+n) ≤
        (k+3084)*C.size+196*(m*(m-1)) := by
  obtain ⟨D⟩ := choose_ends f k t
  obtain ⟨S,hs,hc',hd⟩ := D.select f hc ht
  have hp : 0 < m := by unfold cutoff at hm;omega
  obtain ⟨T,H,hH,M,B⟩ := D.batch f hc ht hs hd ⟨0,Nat.mul_pos hp hp⟩
  refine ⟨S.card,hc',?_⟩
  have h := B.charge f.toPack hk hm hc
  rw [hH] at h
  linarith only [h]

end QGCT.Quantum.Grove
