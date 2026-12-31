module

public import QGCT.Gap.CubeParity

/-!
# Self-dual Boolean functions of equal decrease with different prices

Parity on nine bits and the signed encoding of complemented parity
on seven bits are both self-dual functions on nine bits. Both have
decrease four. Their ordinary two-row costs coincide, while their
optimal submodular prices and two-copy costs differ.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.FourCube

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m k : ℕ} {f : BooleanFunction n}

theorem relabel_le (f : BooleanFunction n) (g : BooleanFunction m)
    (u : BitString m → BitString n) (hm : Monotone u)
    (hs : ∀ x y, x ≤ y → (f (u x) = true → f (u y) = true) → g x = true → g y = true) :
    decrease (panel {g}) ≤ decrease (panel {f}) := by
  have hr := isDescentRank_decreaseTo (panel {f})
  apply decrease_le_of_descentRank (rank := fun x => decreaseTo (panel {f}) (u x))
  · refine ⟨fun _ _ h => hr.monotone (hm h),?_⟩
    intro x y h he
    apply panel_le.mpr
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact hs x y h (panel_le.mp (hr.preserves_eq (hm h) he) _ (Set.mem_singleton _))
  exact fun _ => decreaseTo_le_decrease _ _

theorem face_mono (n : ℕ) : Monotone (face (n := n)) := by
  intro x y h i
  induction i using Fin.cases with
  | zero => exact le_rfl
  | succ i =>
    induction i using Fin.cases with
    | zero => exact le_rfl
    | succ i => simpa [face] using h i

theorem majority_form (hf : SelfDual f) (x : BitString (n+2)) :
    signedWire f x = med (x 0) (x 1) (f (lowerBits (lowerBits x))) := by
  have hh : f (fun i => !(x i.succ.succ)) = !(f (lowerBits (lowerBits x))) :=
    hf (lowerBits (lowerBits x))
  cases h₁ : x 0 <;> cases h₂ : x 1 <;>
    simp [signedWire,h₁,h₂,med,hh]
  rfl

theorem med_mono : ∀ a b c x y z : Bool, a ≤ x → b ≤ y →
    (c = true → z = true) → med a b c = true → med x y z = true := by decide

theorem signed_decrease (hf : SelfDual f) :
    decrease (panel {signedWire f}) = decrease (panel {f}) := by
  apply le_antisymm
  · apply relabel_le _ _ (fun x => lowerBits (lowerBits x))
      (fun _ _ h i => h i.succ.succ)
    intro x y h
    rw [majority_form hf x,majority_form hf y]
    exact med_mono _ _ _ _ _ _ (h 0) (h 1)
  apply relabel_le _ _ face (face_mono n)
  intro x y _ h
  change readWire (signedWire f) x = true → readWire (signedWire f) y = true at h
  rw [read_signed] at h
  exact h

def negParity (n : ℕ) : BooleanFunction n := fun x => !(parity n x)

theorem neg_rank_lower (hk : k ≤ n) :
    (k+1)/2 ≤ decreaseTo (panel {negParity n}) (prefixOnes n k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hp : prefixOnes n k ≤ prefixOnes n (k+1) := by
      intro i
      rw [Bool.le_iff_imp]
      simp only [prefixOnes,decide_eq_true_eq]
      omega
    have hr := isDescentRank_decreaseTo (panel {negParity n})
    have hu : decreaseTo (panel {negParity n}) (prefixOnes n k) ≤
        decreaseTo (panel {negParity n}) (prefixOnes n (k+1)) := hr.monotone hp
    have hh := ih (by omega)
    by_cases he : k%2 = 0
    · have hg : decreaseTo (panel {negParity n}) (prefixOnes n k) ≠
          decreaseTo (panel {negParity n}) (prefixOnes n (k+1)) := by
        intro ht
        have hf := panel_le.mp (hr.preserves_eq hp ht) _ (Set.mem_singleton (negParity n))
        change negParity n (prefixOnes n k) = true → negParity n (prefixOnes n (k+1)) = true at hf
        simp only [negParity,parity_eq_decide_weight,prefix_weight hk,
          prefix_weight (show k ≤ n by omega),Bool.not_eq_true',decide_eq_false_iff_not] at hf
        omega
      omega
    omega

theorem neg_decrease (n : ℕ) : decrease (panel {negParity n}) = (n+1)/2 := by
  apply le_antisymm
  · apply decrease_le_of_descentRank (rank := fun x => (BitString.weight x+1)/2)
    · refine ⟨fun _ _ h => Nat.div_le_div_right (Nat.add_le_add_right (BitString.monotone_weight h) _),?_⟩
      intro x y h he
      apply panel_le.mpr
      intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      simp only [negParity,parity_eq_decide_weight,Bool.not_eq_true',decide_eq_false_iff_not]
      have hh := BitString.monotone_weight (show x ≤ y from h)
      omega
    intro x
    exact Nat.div_le_div_right (Nat.add_le_add_right (BitString.weight_le_length _) _)
  exact (neg_rank_lower le_rfl).trans (decreaseTo_le_decrease _ _)

def comparator := signedWire (negParity 7)

theorem comparator_decrease : decrease (panel {comparator}) = 4 := by
  have hd : SelfDual (negParity 7) := (parity_dual (by decide : 7%2=1)).neg
  rw [comparator,signed_decrease hd,neg_decrease]

theorem comparator_rate : invariantRate 2 {comparator} = 5/2 := by
  rw [comparator,← signed_singleton,signed_rate,inversion_rate_formula (neg_decrease 7)]
  norm_num [show level ((7+1)/2) = 2 by decide,show slots ((7+1)/2) = 2 by decide,
    show excess ((7+1)/2) = 1 by decide]

theorem comparator_batch (N : ℕ) : invariantCost 2 {comparator} N = N*2+N ⌈/⌉ 2 := by
  rw [comparator,← signed_singleton,signed_cost,inversion_exact (neg_decrease 7)]
  rw [show level ((7+1)/2) = 2 by decide,show slots ((7+1)/2) = 2 by decide,
    show excess ((7+1)/2) = 1 by decide,mul_one]

theorem same_decrease_gap :
    SelfDual (parity 9) ∧ SelfDual comparator ∧
    decrease (panel {parity 9}) = 4 ∧ decrease (panel {comparator}) = 4 ∧
    profileCost 2 {parity 9} = 3 ∧ profileCost 2 {comparator} = 3 ∧
    invariantCost 2 {parity 9} 2 = 6 ∧ invariantCost 2 {comparator} 2 = 5 ∧
    invariantRate 2 {comparator} = 5/2 ∧ 13/5 ≤ invariantRate 2 {parity 9} := by
  exact ⟨parity_dual (by decide),signed_dual _,parity_decrease _,comparator_decrease,
    parity_one,by rw [← invariant_one,comparator_batch]; decide,parity_two,
    by rw [comparator_batch]; decide,comparator_rate,parity_rate⟩

end QGCT.Gap.Slices.FourCube
