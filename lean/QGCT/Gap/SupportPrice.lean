module

public import QGCT.Gap.SupportCoverage

/-!
# Charging binary merges and inversions simultaneously

The coverage price spends nothing at negation gates. One may
therefore add it, in the same units, to any NOT-only submodular
price without increasing the per-gate budget.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Support

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b : ℕ} {S : Pool n} {f g : BooleanFunction n} {i : Fin n}

theorem uses_binary (F : Bool → Bool → Bool) (h : Uses (fun x => F (f x) (g x)) i) :
    Uses f i ∨ Uses g i := by
  obtain ⟨x,hx⟩ := h
  by_cases hf : f (Function.update x i (!(x i))) = f x
  · exact Or.inr ⟨x,fun hg => hx (congrArg₂ F hf hg)⟩
  exact Or.inl ⟨x,hf⟩

theorem uses_neg (h : Uses (fun x => !(f x)) i) : Uses f i := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,fun he => hx (congrArg Bool.not he)⟩

theorem gate_step (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) :
    (covered (insert (applyGate o v) S)).card + notCost o ≤ (covered S).card + 1 := by
  cases o with
  | const a => exact (constant_step S a).trans (Nat.le_succ _)
  | not => exact Nat.add_le_add_right (unary_step (hv 0) (fun i => uses_neg)) _
  | and => exact binary_step (hv 0) (hv 1) (fun i => uses_binary Bool.and)
  | or => exact binary_step (hv 0) (hv 1) (fun i => uses_binary Bool.or)

def price (n : ℕ) : SubmodPrice n 1 where
  value S := (covered S).card
  mono _ _ h := card_le_card (covered_mono h)
  free := by simp
  submod := covered_submod
  step S o v hv := (Nat.le_add_right _ _).trans (gate_step S o v hv)

def joint {p : SubmodPrice n b} (hp : NotOnly p) : SubmodPrice n b where
  value S := (covered S).card*b + p.value S
  mono _ _ h := Nat.add_le_add (Nat.mul_le_mul_right b (card_le_card (covered_mono h))) (p.mono h)
  free := by simp [p.free]
  submod S T := by
    linarith only [Nat.mul_le_mul_right b (covered_submod S T),p.submod S T]
  step S o v hv := by
    linarith only [Nat.mul_le_mul_right b (gate_step S o v hv),hp S o v hv]

theorem coverage_le (S : Pool n) (N : ℕ) :
    N*(covered S).card ≤ batchCost S N := by
  simpa only [price,mul_one] using price_le_batch (price n) Nat.one_pos S N

theorem with_inversions (S : Pool n) (N : ℕ) :
    N*(covered S).card + inversionCost S N ≤ batchCost S N := by
  let h := decrease (panel S)
  obtain ⟨p,hp,he⟩ := capped_certificate (S := S) (h := h) rfl
  have hu := price_le_batch (joint hp) (slots_pos h) S N
  change N*((covered S).card*slots h+p.value S) ≤ _ at hu
  rw [he] at hu
  have hb := slots_pos h
  have hm : N*(covered S).card + N*level h ≤ batchCost S N := by
    apply Nat.le_of_mul_le_mul_right _ hb
    linarith only [hu,Nat.zero_le (N*excess h)]
  apply le_trans (Nat.add_le_add_left (sharp_batch_upper (h := h) (N := N)
    (q := batchCost S N - (N*(covered S).card + N*level h)) rfl ?_) _) (by omega)
  rw [Nat.sub_mul]
  apply Nat.le_sub_of_add_le
  linarith only [hu]

theorem joint_lower (S : Pool n) (N : ℕ) :
    N*(covered S).card + (N*level (decrease (panel S)) +
      (N*excess (decrease (panel S))) ⌈/⌉ slots (decrease (panel S))) ≤ batchCost S N := by
  simpa only [inversion_exact rfl] using with_inversions S N

end QGCT.Gap.Slices.Support
