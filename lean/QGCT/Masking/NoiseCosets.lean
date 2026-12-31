module

public import QGCT.Masking.NoiseCocycle

/-!
# Amplifying a discrepancy along its period classes

A product of at most k translates of a nonidentity sign can be made
negative on k entire period classes or on the whole cube if fewer
classes exist. Every nonzero difference doubles the number of periods.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n k : ℕ} {s : BitString n → ℤ} {u v : BitString n}

theorem add_period (hu : u ∈ periods s) (hv : v ∈ periods s) :
    shift u v ∈ periods s := by
  apply mem_periods.mpr
  intro x
  rw [← shift_assoc,mem_periods.mp hu,mem_periods.mp hv]

theorem periods_double (hv : v ∉ periods s) :
    2 * #(periods s) ≤ #(periods (derivative s v)) := by
  let H := periods s
  have he : v ∈ periods (derivative s v) := by
    apply mem_periods.mpr
    intro x
    rw [derivative,shift_twice,derivative,mul_comm]
  have hd : Disjoint H (H.image (shift v)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,ht,rfl⟩ := mem_image.mp hy
    have hh := add_period hx ht
    rw [← shift_assoc,shift_self,shift_right_zero] at hh
    exact hv hh
  have hc : #(H ∪ H.image (shift v)) = 2 * #H := by
    rw [card_union_of_disjoint hd,card_image_of_injective _ (show Function.Injective (shift v) from (Rigidity.translate v).injective),
      two_mul]
  rw [← hc]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact periods_derivative _ _ h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact add_period he (periods_derivative _ _ hy)

def saturate (s : BitString n → ℤ) (L : Finset (BitString n)) :=
  L.biUnion (fun x => (periods s).image (shift x))

@[simp] theorem mem_saturate {L : Finset (BitString n)} {x : BitString n} :
    x ∈ saturate s L ↔ ∃ y ∈ L, ∃ v ∈ periods s, shift y v = x := by
  simp [saturate]

theorem saturation (s : BitString n → ℤ) (k : ℕ) :
    ∃ L : Finset (BitString n), #L ≤ k ∧ min (2^n) (k * #(periods s)) ≤ #(saturate s L) := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨L,hL,hh⟩ := ih
    by_cases h : ∀ x, x ∈ saturate s L
    · have he : saturate s L = univ := eq_univ_of_forall h
      exact ⟨L,hL.trans (Nat.le_succ _),by simp [he,BitString]⟩
    push Not at h
    obtain ⟨x,hx⟩ := h
    have hd : Disjoint ((periods s).image (shift x)) (saturate s L) := by
      apply disjoint_left.mpr
      intro z hz ht
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      obtain ⟨y,hy,u,hu,heq⟩ := mem_saturate.mp ht
      exact hx (mem_saturate.mpr ⟨y,hy,_,add_period hu hv,by
        rw [shift_assoc,heq,← shift_assoc,shift_self,shift_right_zero]⟩)
    refine ⟨insert x L,(card_insert_le _ _).trans (by omega),?_⟩
    have he : saturate s (insert x L) = (periods s).image (shift x) ∪ saturate s L :=
      biUnion_insert
    rw [he,card_union_of_disjoint hd,card_image_of_injective _ (show Function.Injective (shift x) from (Rigidity.translate x).injective),
      Nat.succ_mul]
    omega

theorem amplify_periods (hs : ∀ x, s x * s x = 1) (hn : ∃ x, s x ≠ 1) (k : ℕ) :
    ∃ m ≤ k, ∃ xs : Fin m → BitString n,
      ∑ a, experiment s xs a ≤ (2:ℤ)^n - 2 * (min (2^n) (k * #(periods s)) : ℕ) := by
  obtain ⟨L,hL,hc⟩ := saturation s k
  obtain ⟨m,hm,xs,he⟩ := prescribe hs hn L
  refine ⟨m,hm.trans hL,xs,?_⟩
  apply (sum_penalty (experiment_sq hs xs) (saturate s L) ?_).trans (by omega)
  intro a ha
  obtain ⟨x,hx,v,hv,rfl⟩ := mem_saturate.mp ha
  rw [shift_comm x]
  simpa only [experiment,← shift_assoc,mem_periods.mp hv] using he x hx

end Noise

end QGCT.Masking
