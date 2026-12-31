module

public import QGCT.Masking.QueryPairsThreshold

/-!
# Network detection and the two-cycle threshold

At every closed place of odd return with two cycles, the same
threshold governs a strict increase of the optimal real network
cost and a one-bit increase after a suitable identity is adjoined.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open FiniteField QGCT.Moments QGCT.TensorPricing QGCT.Langlands QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Pairs

open Witness PlaceGram Leading

variable {n q P u : ℕ} {F : Finset (BooleanFunction n)} {x : BooleanFunction n}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H) (R : Place K)
    {X : Type*} [PseudoMetricSpace X] {a b : X}

theorem rank_pos (q : ℕ) (hf : F.Nonempty) :
    0 < (Witness.gram (power n 2 q) F).rank := by
  obtain ⟨x,hx⟩ := hf
  let A := family F
  have he : cloud A ⊆ A := by
    intro y hy
    obtain ⟨g,hg,c,rfl⟩ := mem_cloud.mp hy
    obtain ⟨f,hf,u,v,rfl⟩ := mem_family.mp hg
    refine mem_family.mpr ⟨_,hf,shift u c,shift v c,?_⟩
    funext z
    simp [translates,pairTable,Noise.shift_assoc]
  rw [family_rank]
  exact (dimension_pos (t := q) (F := A)
    ⟨_,mem_family.mpr ⟨x,hx,origin _,origin _,rfl⟩⟩).trans_le
    (Submodule.finrank_mono (space_mono he))

theorem exposes (ho : Odd (degree R / Nat.gcd H.index (degree R)))
    (hg : Nat.gcd H.index (degree R) = 2) (hab : 0 < dist a b) :
    Exposed a b (raw h s R (@translates n) q) F x ↔ Gains F q x := by
  rw [raw_two h s R ho hg,exposed_iff hab,Gains]

theorem gains_price (ho : Odd (degree R / Nat.gcd H.index (degree R)))
    (hg : Nat.gcd H.index (degree R) = 2) (hab : 0 < dist a b) (hf : F.Nonempty) :
    let D := raw h s R (@translates n) q
    sInf (networkPrices a b (Witness.gram D F)) <
      sInf (networkPrices a b (Witness.gram D (insert x F))) ↔ Gains F q x := by
  dsimp only
  rw [raw_two h s R ho hg,(optimal_networkPrice ..).csInf_eq,(optimal_networkPrice ..).csInf_eq,
    twoSitePrice,twoSitePrice,mul_lt_mul_iff_right₀ hab,Gains]
  exact ⟨fun he => lt_of_not_ge fun h' => he.not_ge (bits_mono (rank_pos _ (insert_nonempty ..)) h'),
    bits_strict (rank_pos q hf)⟩

theorem Transition.network (t : Transition P n u)
    (ho : Odd (degree R / Nat.gcd H.index (degree R)))
    (hg : Nat.gcd H.index (degree R) = 2) (hab : 0 < dist a b) :
    let Detect := fun q x => Exposed a b (raw h s R (@translates n) q) (Table.circuits n u) x
    (∀ q, (∃ x, Detect q x) ↔ threshold (Table.circuits n u) ≤ q) ∧
    (∀ q x, Detect q x → u < size x) ∧
    (∀ q, limit P (Nat.log 2 u) u (n-Nat.log 2 u) ≤ q →
      2^saving P (Nat.log 2 u) u * #{x | ¬ Detect q x} ≤ Fintype.card (BooleanFunction n)) := by
  simp only [exposes h s R ho hg hab]
  refine ⟨fun q => ⟨fun h' => (threshold_spec h').1,fun h' => ?_⟩,fun _ _ => Gains.hard,t.density⟩
  obtain ⟨x,hx⟩ := t.minimum
  exact ⟨x,hx.mono h'⟩

end Coherent.Pairs

end QGCT.Masking
