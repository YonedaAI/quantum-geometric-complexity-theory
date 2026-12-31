module

public import QGCT.Gap.PromiseToggle

/-!
# Repeated XOR extensions

XOR of all seven-bit terms and an arbitrary old function
satisfies the same sparse tests. Its exact minimum NOT
count is given by the old Markov decrease, its terminal
value and the number of terms. The same inversion
formula holds for ordinary independent mask bits.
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

variable {F : Wire (r+7*m)} {α β : ℝ}
local notation "oneWire" => Cslib.Circuits.single

open BooleanSemantics

def potential (f : Wire n) := 2 * decrease (oneWire f) + (f ⊤).toNat

theorem add_potential (hf : f ⊤ = !(g ⊤))
    (hd : decrease (oneWire f) = decrease (oneWire g) + (g ⊤).toNat) :
    potential f = potential g + 1 := by
  rw [potential,potential,hf,hd]
  cases g ⊤ <;> simp
  omega

theorem reduce (h : potential f = potential g + m) :
    decrease (oneWire f) = decrease (oneWire g) + (m + (g ⊤).toNat)/2 := by
  unfold potential at h
  have := Bool.toNat_le (f ⊤)
  omega

def merge (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) : Wire n :=
  fun x => seven (left e x) ^^ g (right e x)

def xorBlocks (g : Wire r) : (m : ℕ) → Wire (r+7*m)
  | 0 => g
  | m+1 => merge (next (r+7*m)) (xorBlocks g m)

theorem merge_potential (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) :
    potential (merge e g) = potential g + 1 := by
  have ht : seven (left e ⊤) = true := by
    rw [show left e ⊤ = ⊤ from rfl]
    decide
  apply add_potential
  · rw [merge,ht,show right e ⊤ = ⊤ from rfl,Bool.true_xor]
  refine toggle (seven ∘ left e) (right e) (install e (ground 7)) g
    (fun _ _ h => Slices.Cut.seven_monotone (fun _ => h _))
    (fun _ _ h _ => h _) ?_ (right_install _ _) ?_ ht (fun _ => rfl)
  · intro x y h j
    obtain ⟨i,rfl⟩ := e.surjective j
    cases i with
    | inl i => simp
    | inr i => simpa using h i
  intro s
  rw [Function.comp_apply,left_install]
  exact seven_zero

theorem xor_value (g : Wire r) (m : ℕ) (x : BitString (r+7*m)) :
    xorBlocks g m x = decide (activity g m x % 2 = 1) := by
  induction m with
  | zero => rw [xorBlocks,activity]; cases g x <;> rfl
  | succ m ih =>
    rw [xorBlocks,merge,activity,ih]
    cases seven (left (next (r+7*m)) x)
    · simp
    simp only [Bool.true_xor,Bool.toNat_true]
    apply Bool.eq_iff_iff.mpr
    simp
    omega

theorem xor_passes (g : Wire r) (m : ℕ) : Passes (expand (full g) m) (xorBlocks g m) := by
  rw [show xorBlocks g m = (fun k : ℕ => decide (k % 2 = 1)) ∘ activity g m from
    funext (xor_value g m)]
  exact by_count g m rfl rfl

theorem xor_decrease (g : Wire r) (m : ℕ) :
    decrease (oneWire (xorBlocks g m)) = decrease (oneWire g) + (m+(g ⊤).toNat)/2 := by
  apply reduce
  induction m with
  | zero => rfl
  | succ m ih => rw [xorBlocks,merge_potential,ih,add_assoc]

theorem xor_minimum (g : Wire r) (m : ℕ) :
    minimumNot (xorBlocks g m) =
      Nat.clog 2 (decrease (oneWire g) + (m+(g ⊤).toNat)/2 + 1) := by
  rw [minimumNot,xor_decrease]

theorem xor_total (hg : ¬ Static g) (m : ℕ) :
    binarySize g + 11*m + Nat.clog 2 (decrease (oneWire g) + (m+(g ⊤).toNat)/2 + 1)
      ≤ poolCost {xorBlocks g m} := by
  rw [← xor_minimum]
  exact (Nat.add_le_add_right (completion_binary hg (xor_passes g m)) _).trans (split_lower _)

theorem lift_potential (g : Wire r) : potential (balancedLift g) = potential g + 1 := by
  apply add_potential
  · exact Bool.true_xor _
  refine toggle (firstBit r) Fin.tail (Xor.pin false) g
    (fun _ _ h => h 0) (fun _ _ h i => h (Fin.succ i)) ?_ ?_ ?_ rfl (fun _ => rfl)
  · intro x y h i
    cases i using Fin.cases with
    | zero => simp [Xor.pin]
    | succ i => simpa [Xor.pin] using h i
  · intro x
    simp [Xor.pin]
  intro s
  simp [firstBit,Xor.pin]

theorem mask_decrease (g : Wire r) (m : ℕ) :
    decrease (oneWire (maskParity g m)) = decrease (oneWire g) + (m+(g ⊤).toNat)/2 := by
  apply reduce
  induction m with
  | zero => rfl
  | succ m ih => rw [maskParity_step,lift_potential,ih,add_assoc]

theorem mask_minimum (g : Wire r) (m : ℕ) :
    minimumNot (maskParity g m) =
      Nat.clog 2 (decrease (oneWire g) + (m+(g ⊤).toNat)/2 + 1) := by
  rw [minimumNot,mask_decrease]

theorem mask_total (hg : ¬ Static g) (m : ℕ) :
    binarySize g + 3*m + Nat.clog 2 (decrease (oneWire g) + (m+(g ⊤).toNat)/2 + 1)
      ≤ poolCost {maskParity g m} := by
  rw [← mask_minimum,← Xor.binary hg]
  exact split_lower _

end QGCT.Gap.PairTests.Isolation.Promise
