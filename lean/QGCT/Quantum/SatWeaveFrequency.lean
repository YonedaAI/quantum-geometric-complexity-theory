module

public import QGCT.Quantum.SatWeaveHeavy

/-!
# A per-table lower bound outside an exponentially small exceptional set
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

variable {Ω : Type} {μ : Gauge Ω} {s : ℕ} {f : Signal Ω}

open QGCT.Quantum.Unbranched

namespace Test

variable {C : Circuit signature L 1} (T : Test L)
    {γ q : ℕ} {H : Finset (BooleanFunction T.b)}

def eighth := 2^(T.b-3)

lemma exact_eighth : 8*T.eighth = 2^T.b := by
  rw [eighth,show 8 = 2^3 by decide,← pow_add]
  exact congrArg (2^·) (by have := T.large;omega)

lemma same_few (hc : ComputesSAT C) (P : Finset (Fin C.size))
    (hP : ∀ t ∈ H, T.high C γ t ⊆ P)
    (hg : 2*C.size+1 ≤ γ*2^T.b) (hu : scale γ ≤ cap T.b)
    (hr : 8192 * massAt C P ≤ 2^T.b) : H.card < 2^(4*T.eighth) := by
  by_contra! h
  have hi := restricted_charge (cap_width T.large) (cap_pos T.large)
    T.projection (T.realizes hc) h
  have he := T.same_cap P hP hg hr
  have hs : 8192*(2*C.size+1) ≤ cap T.b * 2^T.b :=
    (Nat.mul_le_mul_left 8192 hg).trans (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ hu)
  have ht : cap T.b * (4*T.eighth) * 2 = cap T.b * 2^T.b := by
    rw [← T.exact_eighth]
    ring
  have hw := Nat.mul_le_mul_left (cap T.b)
    (show 1024 ≤ 2^T.b from Nat.pow_le_pow_right (n:=2)
      (by decide) (by have := T.large;omega : 10 ≤ T.b))
  omega

def rare (C : Circuit signature L 1) (γ q : ℕ) :=
  univ.filter fun t : BooleanFunction T.b => q * massAt C (T.high C γ t) ≤ T.eighth

lemma rare_images (hg : 2*C.size+1 ≤ γ*2^T.b) (ht : 8*γ ≤ 2^q) :
    ((T.rare C γ q).image (T.high C γ)).card ≤ 2^(2*T.eighth) := by
  have h : 2*C.size ≤ T.eighth*2^q := by
    have hi := Nat.mul_le_mul_left T.eighth ht
    rw [← T.exact_eighth] at hg
    exact le_trans ((Nat.le_add_right _ _).trans hg) (le_trans (le_of_eq (by ring)) hi)
  refine sparse_count h _ ?_
  intro P hP
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hP
  exact (Nat.mul_le_mul_left _ (T.high_count _ _ _)).trans (mem_filter.mp ht).2

/-- A pointwise conclusion for all but an exponentially small fraction
of tables. Each witness is the minimum formula cost on that single
table, with all block bits still free. -/
theorem rare_bound (hc : ComputesSAT C)
    (hg : 2*C.size+1 ≤ γ*2^T.b) (hu : scale γ ≤ cap T.b)
    (hq : 1024 ≤ q) (ht : 8*γ ≤ 2^q) :
    (T.rare C γ q).card ≤ 2^(6*T.eighth) := by
  let R := T.rare C γ q
  let D := R.image (T.high C γ)
  have he : R.card = ∑ P ∈ D, (R.filter fun t => T.high C γ t = P).card :=
    card_eq_sum_card_fiberwise (f:=T.high C γ) (fun _ hx => mem_image_of_mem _ hx)
  have hl (P) (hP : P ∈ D) : (R.filter fun t => T.high C γ t = P).card ≤ 2^(4*T.eighth) := by
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hP
    have hw := (Nat.mul_le_mul_right _ hq).trans (mem_filter.mp hu').2
    have hr : 8192 * massAt C (T.high C γ u) ≤ 2^T.b := by
      have := T.exact_eighth
      omega
    exact (T.same_few hc _ (fun _ h => le_of_eq (mem_filter.mp h).2) hg hu hr).le
  rw [show T.rare C γ q = R from rfl,he]
  refine (sum_le_sum hl).trans ?_
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (T.rare_images hg ht)).trans_eq
    (by rw [← pow_add];congr 1;omega)

end Test

end QGCT.Quantum.SatWeave
