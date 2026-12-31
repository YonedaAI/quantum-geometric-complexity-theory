module

public import QGCT.Quantum.SatMomentCache

/-!
# Private outer formulas and an explicit deletion set
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatMoment

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched SatBlock SatConditional
open scoped Classical BigOperators

variable {n L b c d g h i j k l m p q r s t u w z D H M N R : ℕ}
    {e : BitString n → BitString L} {a : Fin n → Fin L}
    {C : Circuit signature L 1} {P : Finset (Pins C)} {η : ℕ → ℕ}

def retained (C : Circuit signature L 1) (e : BitString n → BitString L)
    (P : Finset (Pins C)) (η : ℕ → ℕ) :=
  ∑ w ∈ signals C \ P, η (least C e w univ)

/-- A capped ledger certifies one fixed set of deletions, before any
of the benchmark levels are requested. -/
lemma trim (ht : 0 < t) (hx : amount C e (min t ∘ η) ≤ D*t) :
    ∃ P : Finset (Pins C), P.card ≤ D ∧ retained C e P η ≤ D*t := by
  let f := fun w => η (least C e w univ)
  let P := (signals C).filter (fun w => t ≤ f w)
  have hs : P ⊆ signals C := filter_subset _ _
  have hh : ∀ A : Finset (Pins C), A ⊆ signals C → (∑ w ∈ A, min t (f w)) ≤ D*t :=
    fun _ hA => (sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => Nat.zero_le _)).trans hx
  refine ⟨P,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ ht
    have he : P.card*t = ∑ w ∈ P, min t (f w) := by
      rw [← smul_eq_mul,← sum_const]
      exact sum_congr rfl fun _ hw => (min_eq_left (mem_filter.mp hw).2).symm
    exact he.trans_le (hh P hs)
  refine le_trans ?_ (hh (signals C \ P) sdiff_subset)
  refine sum_le_sum fun w hw => le_of_eq (min_eq_right ?_).symm
  have hm := mem_sdiff.mp hw
  exact (not_le.mp fun hh => hm.2 (mem_filter.mpr ⟨hm.1,hh⟩)).le

lemma retained_empty (C : Circuit signature L 1) (e : BitString n → BitString L)
    (η : ℕ → ℕ) : retained C e ∅ η = amount C e η := by
  simp [retained,amount]

theorem combine (ha : ∀ x, e x ∘ a = x) (hn : 0 < n) (hp : 0 < p)
    (hcache : ∀ ζ : ℕ → ℕ, (∀ x, ζ x ≤ η x) → Cached e ζ b g p)
    (hm : Dyadic m) (hH : Dyadic H) (he : H = 1 ∨ 4*H ≤ D) (hc : n ≤ H*(m*b)) :
    ∃ (C : Circuit signature L 1) (P : Finset (Pins C)),
      P.card ≤ D ∧ response C e = parity n ∧
      C.size ≤ H*(m*g + 2*m^2) + 4*H ∧ retained C e P η ≤ 3*H*m*p := by
  obtain ⟨k,rfl⟩ := hm
  rcases he with rfl|he
  · rw [one_mul] at hc
    obtain ⟨C,hC,hg,hp'⟩ := (hcache _ (fun _ => le_rfl)).direct ha hn hc
    refine ⟨C,∅,by simp,hC,by omega,?_⟩
    rw [retained_empty]
    linarith only [hp',Nat.zero_le (2^k*p)]
  obtain ⟨l,rfl⟩ := hH
  let t := 2^k*p
  have ht : 0 < t := by unfold t;positivity
  have h := hcache (min t ∘ η) (fun x => min_le_right _ _)
  have hz : ∀ i, (min t ∘ η) i ≤ t := fun _ => min_le_left _ _
  obtain ⟨C,hC,hg,hp'⟩ := ((h.group hz k).bank hz l).close ha hn hc
  have hh : amount C e (min t ∘ η) ≤ (3*2^l)*t := by
    unfold t at *
    linarith only [hp',Nat.mul_le_mul_right (2^k*p) (Nat.sub_le (2^l) 1)]
  obtain ⟨P,hP,hret⟩ := trim ht hh
  refine ⟨C,P,by omega,hC,by omega,?_⟩
  exact hret.trans_eq (by unfold t;ring)

theorem Layout.assemble (h : Layout n r s D R u l H m)
    (ha : ∀ x, e x ∘ a = x) (hr : 0 < r) :
    ∃ (C : Circuit signature L 1) (P : Finset (Pins C)),
      P.card ≤ D ∧ Within C e r ∧
        retained C e P (joint u l) ≤ 144*n*8^l*(8^l*8^u) := by
  have hp : 0 < cachePrice u l := by unfold cachePrice;positivity
  have hn := h.groups.pos.trans_le h.small
  obtain ⟨C,P,hP,hC,hg,hp'⟩ := combine ha hn hp
    (fun _ ht => joint_cache e ht h.base) h.width h.groups h.erase h.cover
  refine ⟨C,P,hP,⟨hC,?_⟩,?_⟩
  · linarith only [hg,Nat.mul_le_mul_left (H*m) h.outer,Nat.mul_le_mul_left r h.upper,
      h.small,Nat.le_mul_of_pos_left n hr]
  unfold cachePrice at hp'
  linarith only [hp',Nat.mul_le_mul_right (8^l*(8^l*8^u)) h.upper]



end QGCT.Quantum.SatMoment
