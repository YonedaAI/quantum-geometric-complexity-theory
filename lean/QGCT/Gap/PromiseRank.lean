module

public import QGCT.Gap.PromiseTable

/-!
# Tracking drops on incomplete tables

Any chain of comparable rows with alternating labels
contributes one unit of twice-the-rank plus output value
per edge. A complete set of mask choices above one
old row therefore adds the same number of drops as in
a full truth table.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Xor
open BooleanSemantics
variable {S : Finset (BitString n)} {x : BitString n} {F : Wire (n+7*m+r)}
  {p : Program signature (n+7*m+r) k} {α β : ℝ}
local notation "oneWire" => Cslib.Circuits.single

theorem pin_le {a b : Bool} {x y : BitString n} (ha : a ≤ b) (hx : x ≤ y) :
    Xor.pin a x ≤ Xor.pin b y := by
  intro i
  cases i using Fin.cases with
  | zero => simpa [Xor.pin] using ha
  | succ j => simpa [Xor.pin] using hx j

theorem zero_mono (n r : ℕ) : Monotone (fun x : BitString n => zeroPrefix x r) := by
  induction r with
  | zero => exact fun _ _ h => h
  | succ r ih => exact fun _ _ h => pin_le le_rfl (ih h)

theorem old_mono (n m : ℕ) : Monotone (includeOld n m) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih =>
    intro x y h i
    obtain ⟨j,rfl⟩ := (next (n+7*m)).surjective i
    cases j with
    | inl j => simp [includeOld]
    | inr j => simpa [includeOld] using ih h j

@[simp] theorem suffix_zero (x : BitString n) (r : ℕ) :
    Xor.suffix n r (zeroPrefix x r) = x := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Xor.suffix,zeroPrefix,Fin.tail_cons,ih]

def topPrefix (x : BitString n) : (r : ℕ) → BitString (n+r)
  | 0 => x
  | r+1 => Xor.pin true (topPrefix x r)

@[simp] theorem suffix_top (x : BitString n) (r : ℕ) :
    Xor.suffix n r (topPrefix x r) = x := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Xor.suffix,topPrefix,Xor.pin,Fin.tail_cons,ih]

theorem score_step {R : BitString n → ℕ} (hR : IsDescentRank id (oneWire f) R)
    {x y : BitString n} (hxy : x ≤ y) (he : f x ≠ f y) :
    2 * R x + (f x).toNat + 1 ≤ 2 * R y + (f y).toNat := by
  have hm : R x ≤ R y := hR.monotone hxy
  rcases hm.eq_or_lt with h|h
  · have hu : f x ≤ f y := hR.preserves_eq hxy h 0
    have hh := (by decide : ∀ a b : Bool, a ≤ b → a ≠ b → a.toNat + 1 ≤ b.toNat)
      _ _ hu he
    omega
  have := Bool.toNat_le (f x)
  omega

theorem score_lower (r : ℕ) {h : Wire (n+r)} {R : BitString (n+r) → ℕ}
    (hR : IsDescentRank id (oneWire h) R)
    (he : ∀ s, Xor.suffix n r s = x → h s = maskParity f r s) :
    2 * R (zeroPrefix x r) + (f x).toNat + r ≤
      2 * R (topPrefix x r) + (h (topPrefix x r)).toNat := by
  induction r with
  | zero =>
    have hx : h x = f x := he _ rfl
    change 2 * R x + (f x).toNat + 0 ≤ 2 * R x + (h x).toNat
    rw [hx,add_zero]
  | succ r ih =>
    let u : BitString (n+r) → BitString (n+r+1) := Xor.pin false
    have hm : Monotone u := fun _ _ h => pin_le le_rfl h
    have hd : IsDescentRank id (oneWire (h ∘ u)) (R ∘ u) :=
      ⟨fun _ _ h => hR.monotone (hm h),fun _ _ h hh => hR.preserves_eq (hm h) hh⟩
    have hh (b : Bool) (s : BitString (n+r)) (hs : Xor.suffix n r s = x) :
        h (Xor.pin b s) = (b ^^ maskParity f r s) := by
      rw [he _ (by simp [Xor.suffix,Xor.pin,hs]),maskParity_step,Xor.pin,balancedLift_cons]
    have hl := ih hd (fun s hs => (hh false _ hs).trans (Bool.false_xor _))
    have ha : h (u (topPrefix x r)) ≠ h (topPrefix x (r+1)) := by
      rw [show u = Xor.pin false from rfl,topPrefix,
        hh _ _ (suffix_top x r),hh _ _ (suffix_top x r)]
      simp
    have hu := score_step hR (pin_le (by decide : false ≤ true) le_rfl) ha
    change 2 * R (u (zeroPrefix x r)) + (f x).toNat + (r+1) ≤ _
    simp only [Function.comp_apply] at hl
    exact (show _ ≤ 2 * R (u (topPrefix x r)) +
      (h (u (topPrefix x r))).toNat + 1 by omega).trans hu

theorem rank_anchor (r : ℕ) {h : Wire (n+r)} {R : BitString (n+r) → ℕ}
    (hR : IsDescentRank id (oneWire h) R)
    (he : ∀ s, Xor.suffix n r s = x → h s = maskParity f r s) :
    R (zeroPrefix x r) + (r+(f x).toNat)/2 ≤ R (topPrefix x r) := by
  have := score_lower r hR he
  have := Bool.toNat_le (h (topPrefix x r))
  omega

theorem bound_at {u : BitString r → BitString n} (hm : Monotone u)
    (he : ∀ x, f (u x) = g x) :
    decrease (oneWire g) ≤ decreaseTo (oneWire f) (u ⊤) := by
  have hr := isDescentRank_decreaseTo (oneWire f)
  refine decrease_le_of_descentRank (rank:=decreaseTo (oneWire f) ∘ u)
    ⟨fun _ _ h => hr.monotone (hm h),?_⟩ (fun _ => hr.monotone (hm le_top))
  intro x y h hh i
  change g x ≤ g y
  rw [← he,← he]
  exact hr.preserves_eq (hm h) hh 0

end QGCT.Gap.PairTests.Isolation.Promise
