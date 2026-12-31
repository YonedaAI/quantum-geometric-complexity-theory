module

public import QGCT.Quantum.PinCutWire

/-!
# The combined inequality after pinning

Only the exceptional terminals incur an extra six units. Each such expense is covered either by a raw-only gate, a nonexternal wire, or one of at most 8m collisions.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.PinCut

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


include f hm hc he hi in
lemma intake_total (k t : ℕ) :
    (∑ i, (incidences A (v i)).card * fee A i.val) + 6*(billable A k t).card ≤
      24*(incoming A).card+6*(crowded A).card+6*(special A).card+2*(spare A k t).card := by
  have h := sum_le_sum (s:=incoming A) fun _ hw => intake f hm hc v he hi k t hw
  have hu (X : Finset (Wire (m*m) C.size)) :
      ((incoming A).filter fun w => w ∈ X).card ≤ X.card :=
    card_le_card fun _ hw => (mem_filter.mp hw).2
  have hn : ((incoming A).filter fun w => w ∈ billable A k t) = billable A k t := by
    ext w
    exact mem_filter.trans ⟨And.right,fun h => ⟨narrow_sub A (mem_filter.mp h).1,h⟩⟩
  rw [sum_add_distrib,sum_comm,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    sum_boole,sum_boole,sum_boole,sum_boole,hn] at h
  simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have := (hu (priority A k t)).trans (priority_count f k t)
  have : ((incoming A).filter fun w => w ∈ raw_gates A).card ≤ (crowded A).card :=
    (hu _).trans card_image_le
  have := hu (special A)
  unfold incidences
  omega

include f hm hc in
theorem omissions (k t : ℕ) :
    22*(omitted A).card+6*(billable A k t).card ≤
      24*(incoming A).card+6*(crowded A).card+6*(special A).card+2*(spare A k t).card+
        8*((refund A).card+(duplicate A).card)+4*(premium A).card := by
  choose v hv he using fun i : ↥(omitted A) => Promised.tag i.property
  have hi : Function.Injective v := fun i j h => Subtype.ext
    (Promised.unique_tag hm hc f.toFrame (he i) (h.symm ▸ he j))
  have hh := sum_le_sum (s:=univ) fun i _ => fee_pays f hm hc i.property (hv i) (he i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id] at hh
  have := intake_total f hm hc v he hi k t
  have := subtype_count (A:=A) (refund A)
  have := subtype_count (A:=A) (duplicate A)
  have := subtype_count (A:=A) (premium A)
  omega

open QGCT.Quantum.Promised (clean)

include f hc in
theorem structure_count (hm : 42 ≤ m) (hs : ∀ p ∈ A, Tied p) (ht : 2*(k+1)^t+2 < m) :
    22*(m*(m-1)) ≤ 6*C.size+22*(clean A).card+
      146*A.card+54*(extra A).card+36*(leftovers A).card+
      6*((large C k).card+(transition A k t).card)+224*m+242 := by
  let S := selected A ∪ clean A
  let U := Brief.fused C (arcInputs m) 3
  have hN : (arcInputs m).card ≤ (omitted A).card+(S ∪ used A ∪ U).card :=
    card_le_card_sdiff_add_card
  rw [card_arcInputs] at hN
  have hb : S.card ≤ (selected A).card+(clean A).card := card_union_le _ _
  have hu : U.card ≤ 8*m+2^3 := Brief.hamiltonian_fused (by omega) hc 3
  have := card_union_le S (used A)
  have := card_union_le (S ∪ used A) U
  have := price f (by omega) hc ht
  have := special_count f hc hm
  have := omissions f (by omega) hc k t
  have := incoming_count A
  have := Reclaim.exposure f.toPack hs
  have := f.bounds
  omega

end QGCT.Quantum.PinCut
