module

public import QGCT.Masking.QueryFusionSharp

/-!
# A family of pairwise compatible tables for every usable-order set

The same oscillatory background serves every assignment to the
hidden coordinates. Every pair therefore has exact low-order data and
the required uniform bounds on all remaining powered moments.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Mixed (amplitude hidden)
open Magnitude (extent)

variable {t p l : ℕ} {S : Set ℕ}

def Packet (n d t m : ℕ) (S : Set ℕ) :=
  ∃ (A : Set (BooleanFunction n)) (g : BooleanFunction n), g ∈ A ∧ size g ≤ Mixed.budget n d ∧
    2^(2^m-1) ≤ A.ncard ∧ ∀ f ∈ A, ∀ v ∈ A,
      Signed S f v ∧ Band f v d (amplitude n d (2*t*m+m))

theorem packet_step (hm : 0 < m) (D : ℕ)
    (he : extent S (2*t*m+m+r+1) = t) :
    Packet (2*t*m+m+r+1) D t m S := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let n := 2*t*m+m+r+1
  obtain ⟨u,hu,hg⟩ := Oscillation.reference (m+r) D
  let F := fun a : BooleanFunction m => Noise.balance (Mixed.splice (2*t) u a)
  let z : BooleanFunction m := fun _ => false
  have hi : Function.Injective F :=
    (Noise.balance_injective _).comp (Mixed.splice_injective _ _)
  have hh : 2^(2^m) ≤ (Set.range F).ncard := by
    rw [Set.ncard_range_of_injective hi]
    simp [Nat.card_eq_fintype_card,BooleanFunction,BitString]
  refine ⟨Set.range F,F z,⟨z,rfl⟩,?_,(Nat.pow_le_pow_right (by decide)
    (Nat.sub_le _ _)).trans hh,?_⟩
  swap
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    have hl := Nat.le_mul_of_pos_right (2*t) hm
    exact ⟨Magnitude.balanced_signed (Mixed.splice_sample (2*t) u a b) he (by omega),
      (Mixed.splice_band _ hg a b (Nat.le_succ _)).balance (by positivity)⟩
  apply (Magnitude.balanced_size _).trans
  apply (Nat.add_le_add_right (Mixed.splice_cost (2*t) u) 4).trans
  have hc : Oscillation.cost (m+r) D ≤ Oscillation.cost n D := by
    have hl : m+r ≤ n := by unfold n; omega
    unfold Oscillation.cost evalCost stepCost
    gcongr
  have ho := evalCost_le_easyBudget (N := n) (k := 2*t) (m := m) (by unfold n; omega)
  have hr : r ≤ n := by unfold n; omega
  change _ ≤ Mixed.budget n D
  unfold Mixed.budget
  omega

theorem packet (hp : 0 < p) (n d : ℕ) (S : Set ℕ) :
    Packet n d (extent S n) (hidden n (extent S n) p) S := by
  let t := extent S n
  let m := hidden n t p
  change Packet n d t m S
  rcases Nat.eq_zero_or_pos m with hm|hm
  · let f := Noise.emptyTable n
    refine ⟨{f},f,Set.mem_singleton _,(zero_size _).trans ?_,?_,?_⟩
    · unfold Mixed.budget
      omega
    · simp [hm]
    rintro _ (rfl : _ = f) _ (rfl : _ = _)
    exact ⟨fun _ _ _ => rfl,fun _ _ _ => Or.inl rfl⟩
  have hh : 2*t*m+m ≤ n-1 :=
    (Nat.le_mul_of_pos_left _ hp).trans (Mixed.fits ..)
  have he : 2*t*m+m+(n-1-(2*t*m+m))+1 = n := by omega
  have h := packet_step (r := n-1-(2*t*m+m)) (S := S) (t := t) hm d (by rw [he])
  rwa [he] at h

end Coherent.Quotients.Fusion

end QGCT.Masking
