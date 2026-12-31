module

public import QGCT.Quantum.GroveTax

/-!
# Combining payments with the original packing budget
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

open QGCT.Quantum.Pivotal (raw_gates cap)

variable (v : ↥(omitted A) → Wire (m*m) C.size)
  (he : ∀ i, Tags A i.val (v i)) (hi : Function.Injective v)

open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

include f hm hc he hi


lemma intake_total :
    (∑ i, (incidences A (v i)).card * tax A i.val) + 1*(narrow A).card ≤
      5*(incoming A).card+1*(crowded A).card := by
  have h := sum_le_sum (s:=incoming A) fun _ hw => intake f hm hc v he hi hw
  have hu : ((incoming A).filter fun w => w ∈ raw_gates A).card ≤ (crowded A).card :=
    (card_le_card (show _ ⊆ raw_gates A from fun _ hw => (mem_filter.mp hw).2)).trans card_image_le
  have hn : ((incoming A).filter fun w => w ∈ narrow A) = narrow A := by
    ext w
    exact mem_filter.trans ⟨And.right,fun h => ⟨narrow_sub A h,h⟩⟩
  rw [sum_add_distrib,sum_comm,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,← mul_sum,sum_boole,sum_boole,Nat.cast_id,hn] at h
  simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  unfold incidences
  omega

omit he hi in
theorem omissions :
    4*(omitted A).card+1*(narrow A).card ≤
      5*(incoming A).card+1*(crowded A).card+
        1*((refund A).card+(duplicate A).card)+1*(premium A).card := by
  choose v hv he using fun i : ↥(omitted A) => Promised.tag i.property
  have hi : Function.Injective v := fun i j h => Subtype.ext
    (Promised.unique_tag hm hc f.toFrame (he i) (h.symm ▸ he j))
  have hh := sum_le_sum (s:=univ) fun i _ => tax_pays f hm hc i.property (hv i) (he i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id] at hh
  have := intake_total f hm hc v he hi
  have := subtype_count (A:=A) (refund A)
  have := subtype_count (A:=A) (duplicate A)
  have := subtype_count (A:=A) (premium A)
  omega

open QGCT.Quantum.Promised (clean)

omit he hi in
theorem structure_count (hs : ∀ p ∈ A, Tied p) (ht : 2*(k+1)^t+2 < m) :
    4*k*(m*(m-1)) ≤ (k+1)*C.size+
      k*(4*(clean A).card+31*A.card+11*(extra A).card+6*(leftovers A).card+
        (large C k).card+(transition A k t).card+(terminals A k t).card+32*m+43) := by
  let S := selected A ∪ clean A
  let U := Brief.fused C (arcInputs m) 3
  have hN : (arcInputs m).card ≤ (omitted A).card+(S ∪ used A ∪ U).card :=
    card_le_card_sdiff_add_card
  rw [card_arcInputs] at hN
  have hb : S.card ≤ (selected A).card+(clean A).card := card_union_le _ _
  have hu : U.card ≤ 8*m+2^3 := Brief.hamiltonian_fused hm hc 3
  have hx : 4*(m*(m-1))+(narrow A).card ≤ 4*(selected A).card+(refund A).card+(duplicate A).card+
      (premium A).card+(spent A).card+(crowded A).card+
      4*(clean A).card+31*A.card+10*(extra A).card+5*(leftovers A).card+32*m+42 := by
    have := card_union_le S (used A)
    have := card_union_le (S ∪ used A) U
    have := Grove.omissions f hm hc
    have := incoming_count A
    have := Reclaim.exposure f.toPack hs
    have := f.bounds
    omega
  have ht' := rate f hm hc ht
  linarith only [Nat.mul_le_mul_left k hx,ht']

end QGCT.Quantum.Grove
