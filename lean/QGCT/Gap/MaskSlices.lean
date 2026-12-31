module

public import QGCT.Gap.MaskDistance

/-!
# Balancing and conditional disagreement on every small slice

The parity of the fresh bits, complemented once, has the same
joint profiles. Its error is exponentially small even after an
arbitrary assignment to the named coordinates.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Xor

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open BooleanSemantics

variable {f : Wire n} {U : Pool n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def amountOn (S : Finset (Fin n)) (a : ↥S → Bool) :=
  #{x | BooleanSemantics.visible S x = a}

def errorsOn (S : Finset (Fin n)) (a : ↥S → Bool) (f g : Wire n) :=
  #{x | BooleanSemantics.visible S x = a ∧ f x ≠ g x}

theorem amount_eq (S : Finset (Fin n)) (a : ↥S → Bool) :
    2^S.card * amountOn S a = 2^n := by
  let W := {i : Fin n // i ∉ S} → Bool
  let e : BitString n ≃ (↥S → Bool) × W :=
    Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)
  have he : amountOn S a = Fintype.card W := by
    rw [← card_univ]
    apply card_bij (fun x _ => (e x).2)
    · exact fun _ _ => mem_univ _
    · intro x hx y hy h
      apply e.injective
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h
    intro y _
    obtain ⟨x,hx⟩ := e.surjective (a,y)
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst hx⟩,congrArg Prod.snd hx⟩
  rw [he]
  simpa only [BitString,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr e).symm

theorem slice_bound (f : Wire n) (m r : ℕ) (S : Finset (Fin (n+7*m+r))) (a : ↥S → Bool) :
    64^m * errorsOn S a (hard f m r) (easy n m r) ≤
      13^m * 2^S.card * amountOn S a := by
  have hh : errorsOn S a (hard f m r) (easy n m r) ≤ distance (hard f m r) (easy n m r) :=
    card_le_card (by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩)
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [hard_distance,mul_assoc,amount_eq]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (rejected_le f)))).trans
  rw [pow_add,pow_add, pow_mul]
  have he : 64^m * 26^m = 13^m * (2^7)^m := by
    rw [← mul_pow,← mul_pow]
    rfl
  calc
    _ = (64^m * 26^m) * 2^n * 2^r := by ring
    _ ≤ 13^m * (2^n * (2^7)^m * 2^r) := by rw [he]; exact le_of_eq (by ring)

theorem slice_dyadic (f : Wire n) (m r : ℕ) (S : Finset (Fin (n+7*m+r))) (a : ↥S → Bool)
    {d : ℕ} (hd : d + S.card ≤ 2*m) :
    2^d * errorsOn S a (hard f m r) (easy n m r) ≤ amountOn S a := by
  have hh := slice_bound f m r S a
  have hs : 13^m * (2^S.card * 2^d) ≤ 64^m := by
    rw [← pow_add]
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show S.card+d ≤ 2*m by omega))).trans
    rw [pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 13^m * 2^S.card by positivity)
  rw [← mul_assoc, mul_assoc (13^m)]
  exact (Nat.mul_le_mul_right _ hs).trans hh

theorem easy_cost (n m d : ℕ) : poolCost {easy n m (d+1)} ≤ 4*d + 1 := by
  rw [Slices.Lift.cost_single,easy]
  have he : maskParity (fun _ : BitString (n+7*m) => true) (d+1) =
      fun x => !(maskParity (fun _ : BitString (n+7*m) => false) (d+1) x) := by
    suffices ∀ r, maskParity (fun _ : BitString (n+7*m) => true) r =
        fun x => !(maskParity (fun _ : BitString (n+7*m) => false) r x) from this _
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [maskParity_step,maskParity_step,ih]
      funext x
      simp [balancedLift]
  rw [he,← Slices.Lift.cost_single]
  obtain ⟨p,hp⟩ := poolCost_spec ({maskParity (fun _ : BitString (n+7*m) => false) (d+1)} : Pool _)
  obtain ⟨q,_,hq,_⟩ := Slices.Full.append p .not _ (fun _ => hp (Set.mem_singleton _))
  have hl := easy_mask_complexity (n+7*m) d
  rw [← Slices.Lift.cost_single] at hl
  exact (poolCost_le q (Set.singleton_subset_iff.mpr hq)).trans (by omega)

end QGCT.Gap.PairTests.Isolation.Xor
