module

public import Cslib.Computability.Circuit.Boolean.Counting
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Computability.Circuit.Boolean.Shannon
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Synthesis
import Mathlib.Tactic.Ring

/-!
# Balanced functions of sharply different De Morgan complexity

The first bit XOR an arbitrary function of the remaining bits is perfectly
balanced. Moreover it is obtained from the first projection by an involution
of the truth-table rows. Counting CSLib's shared DAGs gives an exponential
separation within this family, with an explicit threshold from seven inputs.
Fixing the first bit also transfers CSLib's asymptotic Shannon lower bound.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Cslib Cslib.Circuits Finset
open Cslib.Circuits.Boolean (signature interpretation)

variable {n s : ℕ}

/-- The first input projection costs no gates. -/
def firstBit (n : ℕ) : BooleanFunction (n + 1) := fun x => x 0

/-- XOR the output with one new input. -/
def balancedLift (f : BooleanFunction n) : BooleanFunction (n + 1) :=
  fun x => x 0 ^^ f (Fin.tail x)

/-- Half of the entries in the truth table are true. -/
def IsBalancedTable (g : BooleanFunction (n + 1)) : Prop :=
  #{x | g x = true} = 2 ^ n

@[simp] theorem balancedLift_cons (f : BooleanFunction n) (b : Bool) (x : BitString n) :
    balancedLift f (Fin.cons b x) = (b ^^ f x) := by
  simp [balancedLift]

theorem balancedLift_injective : Function.Injective (balancedLift (n := n)) := by
  intro f g h
  funext x
  simpa only [balancedLift_cons, Bool.false_xor] using congrFun h (Fin.cons false x)

theorem card_balancedLift_range : (Set.range (balancedLift (n := n))).ncard = 2 ^ (2 ^ n) := by
  rw [Set.ncard_range_of_injective balancedLift_injective]
  simp [Nat.card_eq_fintype_card, BooleanFunction, BitString]

theorem balancedLift_balanced (f : BooleanFunction n) : IsBalancedTable (balancedLift f) := by
  let T := univ.filter (fun x => balancedLift f x = true)
  have he : T.card = (univ : Finset (BitString n)).card := by
    apply card_bij (fun x _ => Fin.tail x)
    · exact fun _ _ => mem_univ _
    · intro x hx y hy hxy
      have h₁ := (mem_filter.mp hx).2
      have h₂ := (mem_filter.mp hy).2
      unfold balancedLift at h₁ h₂
      rw [hxy] at h₁
      have h0 : x 0 = y 0 := by
        cases hx' : x 0 <;> cases hy' : y 0 <;> cases hf : f (Fin.tail y) <;>
          simp [hx', hy', hf] at h₁ h₂ ⊢
      exact (Fin.cons_self_tail x).symm.trans (by rw [h0, hxy, Fin.cons_self_tail])
    · intro z _
      refine ⟨Fin.cons (!(f z)) z, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.tail_cons _ _⟩
      rw [balancedLift_cons]
      cases f z <;> rfl
  change T.card = _
  simpa only [card_univ, BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using he

theorem firstBit_balanced (n : ℕ) : IsBalancedTable (firstBit n) := by
  have he : balancedLift (fun _ : BitString n => false) = firstBit n := by
    funext x
    simp [balancedLift, firstBit]
  rw [← he]
  exact balancedLift_balanced _

@[simp] theorem firstBit_complexity (n : ℕ) :
    complexity interpretation (single (firstBit n)) = 0 := by
  have hc : (Circuit.wiring signature (fun _ : Fin 1 => (0 : Fin (n + 1)))).Computes
      interpretation (single (firstBit n)) := fun _ => rfl
  exact Nat.eq_zero_of_le_zero (complexity_le_of_computes _ hc)

/-- Only the first bit of the row changes, with the other bits retained. -/
def toggleFirst (f : BooleanFunction n) (x : BitString (n + 1)) : BitString (n + 1) :=
  Fin.cons (balancedLift f x) (Fin.tail x)

theorem toggleFirst_involutive (f : BooleanFunction n) : Function.Involutive (toggleFirst f) := by
  intro x
  unfold toggleFirst
  rw [balancedLift_cons, Fin.tail_cons]
  have he : (balancedLift f x ^^ f (Fin.tail x)) = x 0 := by
    unfold balancedLift
    cases x 0 <;> cases f (Fin.tail x) <;> rfl
  rw [he, Fin.cons_self_tail]

def rowInvolution (f : BooleanFunction n) : Equiv.Perm (BitString (n + 1)) :=
  Function.Involutive.toPerm (toggleFirst f) (toggleFirst_involutive f)

@[simp] theorem firstBit_rowInvolution (f : BooleanFunction n) (x : BitString (n + 1)) :
    firstBit n (rowInvolution f x) = balancedLift f x :=
  rfl

/-- Fix the new input to false with one constant gate, then reuse the
entire circuit for the lifted function. -/
theorem complexity_le_balancedLift_add_one (f : BooleanFunction n) :
    complexity interpretation (single f) ≤
      complexity interpretation (single (balancedLift f)) + 1 := by
  obtain ⟨c, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation)
    (f := single (balancedLift f))
  let g (i : Fin (n + 1)) : BooleanFunction n := fun x => Fin.cons (α := fun _ => Bool) false x i
  have hg (i : Fin (n + 1)) : g i ∈ inputs n ∪ ({fun _ => false} : Set (BooleanFunction n)) := by
    cases i using Fin.cases with
    | zero => exact Set.mem_union_right _ rfl
    | succ i => exact Set.mem_union_left _ ⟨i, by funext x; simp [g]⟩
  have hmem : {f} ⊆ Set.range (fun j x => c.eval interpretation (fun i => g i x) j) := by
    refine Set.singleton_subset_iff.mpr ⟨0, ?_⟩
    funext x
    change c.eval interpretation (Fin.cons false x) 0 = _
    rw [hc, single_apply, balancedLift_cons, Bool.false_xor]
  have h := (Synthesis.const (s := inputs n) false).trans
    ((Synthesis.circuit (I := interpretation) c g hg).mono Set.Subset.rfl hmem (le_refl _))
  simpa only [hs, Nat.add_comm] using h.complexity_le

/-- An explicit consequence of the factorial-corrected counting theorem
for genuine De Morgan DAGs. `s` is the total number of gates. -/
theorem card_small_dags (hn : n + 1 + s + 1 ≤ 2 ^ n) :
    (Boolean.computableFunctions (n + 1) s).ncard ≤ 2 ^ (2 * n + (2 * n + 3) * s) := by
  have h := Boolean.card_computableFunctions_mul_factorial_le (n + 1) s
  have hb : 5 * (n + 1 + s + 1) ^ 2 ≤ 2 ^ (2 * n + 3) := by
    calc
      5 * (n + 1 + s + 1) ^ 2 ≤ 2 ^ 3 * (2 ^ n) ^ 2 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hn _)
      _ = 2 ^ (2 * n + 3) := by rw [← pow_mul, mul_comm n 2, mul_comm, pow_add]
  refine (Nat.le_mul_of_pos_right _ (Nat.factorial_pos s)).trans (h.trans ?_)
  calc
    (s + 1) * (5 * (n + 1 + s + 1) ^ 2) ^ s * (n + 1 + s) ≤
      2 ^ n * (2 ^ (2 * n + 3)) ^ s * 2 ^ n :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hb _)) (by omega)
    _ = 2 ^ (2 * n + (2 * n + 3) * s) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

private theorem eight_mul_lt_pow (hn : 6 ≤ n) : 8 * n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [pow_succ]
    omega

theorem card_small_dags_lt (hn : 6 ≤ n) :
    (Boolean.computableFunctions (n + 1) (2 ^ n / (4 * n))).ncard < 2 ^ (2 ^ n) := by
  let s := 2 ^ n / (4 * n)
  have hp := eight_mul_lt_pow hn
  have hs : s * (4 * n) ≤ 2 ^ n := Nat.div_mul_le_self _ _
  have h₁ := (Nat.mul_le_mul_left s (show 4 ≤ 4 * n by omega)).trans hs
  have h₂ := Nat.mul_le_mul_right s (show 2 * n + 3 ≤ 3 * n by omega)
  rw [show s * (4 * n) = 4 * (n * s) by ring] at hs
  rw [mul_assoc] at h₂
  exact lt_of_le_of_lt (card_small_dags (n := n) (s := s) (by omega))
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega))

/-- For every arity of at least seven, one balanced lift already beats the
stated exponential budget. This is a counting existence result. -/
theorem exists_hard_balancedLift (hn : 6 ≤ n) :
    ∃ f : BooleanFunction n,
      2 ^ n / (4 * n) < complexity interpretation (single (balancedLift f)) := by
  have hcard := card_small_dags_lt hn
  rw [← card_balancedLift_range] at hcard
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Set.not_subset.mp (fun h => (not_le_of_gt hcard) (Set.ncard_mono h))
  refine ⟨f, lt_of_not_ge fun hs => hf ?_⟩
  obtain ⟨c, hc, he⟩ := exists_computes_size_eq_complexity (I := interpretation)
    (f := single (balancedLift f))
  exact Boolean.mem_computableFunctions.mpr ⟨c, hc, he.trans_le hs⟩

/-- A perfectly balanced projection and an exponentially costly balanced
function in its very same orbit under truth-table row permutations. -/
theorem exists_balanced_separation (hn : 6 ≤ n) :
    ∃ g h : BooleanFunction (n + 1), IsBalancedTable g ∧ IsBalancedTable h ∧
      (∃ e : Equiv.Perm (BitString (n + 1)), Function.Involutive e ∧ g ∘ e = h) ∧
      complexity interpretation (single g) = 0 ∧
      2 ^ n / (4 * n) < complexity interpretation (single h) := by
  obtain ⟨f, hf⟩ := exists_hard_balancedLift hn
  exact ⟨firstBit n, balancedLift f, firstBit_balanced n, balancedLift_balanced f,
    ⟨rowInvolution f, toggleFirst_involutive f, funext (firstBit_rowInvolution f)⟩,
    firstBit_complexity n, hf⟩

/-- The asymptotic Shannon lower bound is lost by at most one gate when
passing from `n` inputs to this balanced family on `n+1` inputs. -/
theorem eventually_hard_balancedLift :
    ∃ N, ∀ n ≥ N, ∃ f : BooleanFunction n,
      2 ^ n / (n : ℝ) < (complexity interpretation (single (balancedLift f)) : ℝ) + 1 := by
  obtain ⟨N, hN⟩ := Boolean.Shannon.lt_complexity
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨f, hf⟩ := hN n hn
  refine ⟨f, hf.trans_le ?_⟩
  exact_mod_cast complexity_le_balancedLift_add_one f

end QGCT.BooleanSemantics
