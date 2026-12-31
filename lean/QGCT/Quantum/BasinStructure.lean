module

public import QGCT.Quantum.BasinWire
public import QGCT.Quantum.BeaconRatio

/-!
# Saturated components and the gate budget
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Basin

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

open QGCT.Quantum.Tripod (stubs)

include f hm hc he hi in
lemma intake_total (k t : ℕ) :
    (∑ i, (incidences A (v i)).card * charge A i.val) + 12*(billable A k t).card+8*(stubs A).card ≤
      54*(incoming A).card+12*(crowded A).card+12*(special A).card+2*(spare A k t).card := by
  have h := sum_le_sum (s:=incoming A) fun _ hw => intake f hm hc v he hi k t hw
  have hu (X : Finset (Wire (m*m) C.size)) :
      ((incoming A).filter fun w => w ∈ X).card ≤ X.card :=
    card_le_card fun _ hw => (mem_filter.mp hw).2
  have hn : ((incoming A).filter fun w => w ∈ billable A k t) = billable A k t := by
    ext w
    exact mem_filter.trans ⟨And.right,fun h => ⟨narrow_sub A (mem_filter.mp h).1,h⟩⟩
  have hh : ((incoming A).filter fun w => w ∈ stubs A) = stubs A := by
    ext w
    exact mem_filter.trans ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  rw [sum_add_distrib,sum_add_distrib,sum_comm,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    sum_boole,sum_boole,sum_boole,sum_boole,sum_boole,hn,hh] at h
  simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have := (hu (priority A k t)).trans (priority_count f k t)
  have : ((incoming A).filter fun w => w ∈ raw_gates A).card ≤ (crowded A).card :=
    (hu _).trans card_image_le
  have := hu (special A)
  unfold incidences
  omega

include f hm hc in
theorem omissions (k t : ℕ) :
    46*(omitted A).card+12*(billable A k t).card+8*(stubs A).card ≤
      54*(incoming A).card+12*(crowded A).card+12*(special A).card+2*(spare A k t).card+
        14*((refund A).card+(duplicate A).card)+10*(premium A).card := by
  choose v hv he using fun i : ↥(omitted A) => Promised.tag i.property
  have hi : Function.Injective v := fun i j h => Subtype.ext
    (Promised.unique_tag hm hc f.toFrame (he i) (h.symm ▸ he j))
  have hh := sum_le_sum (s:=univ) fun i _ => charge_pays f hm hc i.property (hv i) (he i)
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
    46*(m*(m-1))+8*(stubs A).card ≤ 12*C.size+46*(clean A).card+
      332*A.card+120*(extra A).card+78*(leftovers A).card+
      12*((large C k).card+(transition A k t).card)+464*m+512+6*(terminals A k t).card := by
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


open QGCT.Quantum.Promised (depth)
open QGCT.Quantum.Tripod (Pruned)
include f hc in
theorem bound (ht : 2*(k+1)^t+2 < m) (ha : Pruned A) (hs : ∀ p ∈ A, Tied p)
    (hk : 0 < k) (hm : 12*depth k+30 ≤ m)
    (hm' : Localize.margin k ≤ m-1) (hm'' : 42 ≤ m) :
    ∃ n, 46*(m*(m-1)) ≤ 12*C.size+46*(clean A).card+
      332*A.card+144*(extra A).card+78*(leftovers A).card+234*n+
      12*((large C k).card+(transition A k t).card)+464*m+512 ∧
    3*k*(m*(m-1))+k*(A.card+(extra A).card+(leftovers A).card+n) ≤
      (k+55512)*C.size+196*(m*(m-1)) := by
  obtain ⟨S,D,hS⟩ := cover f hc ht
  refine ⟨S.card,?_,D.charge f.toPack ha hk hm hm' hc⟩
  have := structure_count f hc hm'' hs ht
  omega


end QGCT.Quantum.Basin
