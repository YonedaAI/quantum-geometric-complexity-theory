module

public import QGCT.Moments.Transfer
public import QGCT.Voting.Prices
public import Cslib.Computability.Circuit.Boolean.Counting
public import Mathlib.Data.Nat.Log

/-!
# Comparison with all shared De Morgan circuits

The comparison family is enumerated only for the cardinality bound.
The certificate is a list of rows of polynomial length in the arity,
the tested circuit budget and the inverse margin.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Masking QGCT.Voting
open scoped Classical

namespace QGCT.Moments

variable {n s B k L : ℕ}

def size (f : BooleanFunction n) := complexity interpretation (single f)

def Small (s : ℕ) (f : BooleanFunction n) : Prop := size f ≤ s

theorem small_iff (g : BooleanFunction n) : Small s g ↔ g ∈ Boolean.computableFunctions n s := by
  rw [Boolean.mem_computableFunctions]
  constructor
  · intro hg
    obtain ⟨C,hc,he⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single g)
    exact ⟨C,hc,he.trans_le hg⟩
  rintro ⟨C,hc,he⟩
  exact (complexity_le_of_computes C hc).trans he

def circuitBits (n s : ℕ) : ℕ :=
  let d := Nat.clog 2 (n+s+1)
  d + (3+d*2)*s + d

theorem small_card (n s : ℕ) :
    Fintype.card {g : BooleanFunction n // Small s g} ≤ 2^circuitBits n s := by
  have he : {g : BooleanFunction n | Small s g} = Boolean.computableFunctions n s :=
    Set.ext fun _ => small_iff _
  change Fintype.card ↥{g : BooleanFunction n | Small s g} ≤ _
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, he]
  have h := Boolean.card_computableFunctions_mul_factorial_le n s
  apply le_trans ((Nat.le_mul_of_pos_right _ (Nat.factorial_pos s)).trans h)
  let d := Nat.clog 2 (n+s+1)
  have hd : n+s+1 ≤ 2^d := Nat.le_pow_clog (by decide) _
  change _ ≤ 2^(d+(3+d*2)*s+d)
  rw [pow_add,pow_add, pow_mul _ (3+d*2),pow_add _ 3, pow_mul _ d 2]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hd _)) _)) (by omega)

theorem shift_size (a : BitString n) : complexity interpretation (shift a) ≤ n := by
  obtain ⟨p,hp⟩ := poolCost_spec (coordinates (shift a))
  have hw (i : Fin n) : ∃ w, ∀ x, p.trace interpretation x w = shift a x i :=
    mem_available.mp (hp (show (fun x => shift a x i) ∈ coordinates (shift a) from ⟨i,rfl⟩))
  choose w hw using hw
  exact le_trans (complexity_le_of_computes ⟨p,w⟩ (fun x => funext fun i => hw i x))
    (shift_coordinates a)

theorem flip_size (g : BooleanFunction n) (b : Bool) :
    size (fun x => g x ^^ b) ≤ size g + 1 := by
  cases b with
  | false => simp
  | true =>
    simp only [Bool.xor_true]
    unfold size
    rw [← optimalPrice_singleton, ← optimalPrice_singleton]
    have h := (optimalPrice n).step {g} .not (fun _ => g) (fun _ => rfl)
    exact ((optimalPrice n).mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).trans h

theorem variant_size (g : BooleanFunction n) (a : BitString n) (b : Bool) :
    size (Variant g a b) ≤ size g + n + 1 := by
  have h : size (g ∘ shift a) ≤ n + size g :=
    (complexity_comp_le (I := interpretation) (shift a) (single g)).trans
      (Nat.add_le_add_right (shift_size a) _)
  exact (flip_size _ b).trans (Nat.add_le_add_right (h.trans_eq (Nat.add_comm _ _)) _)

theorem ensemble_bound (v : Fin L → Candidate (n := n) (Small s)) :
    size (majority (fun i => vote (v i))) ≤ L*(s+n+1) + (9*(L-1)+1) := by
  apply (majority_complexity _).trans
  apply Nat.add_le_add_right
  have h (i : Fin L) : size (vote (v i)) ≤ s+n+1 :=
    (variant_size _ _ _).trans (Nat.add_le_add_right
      (Nat.add_le_add_right (v i).1.property _) _)
  simpa [size] using sum_le_sum (s := univ) (fun i _ => h i)

def CircuitTest (B k s : ℕ) (f : BooleanFunction n) : Prop :=
  Separates k (tests n B (circuitBits n s)) f (Small s)

theorem CircuitTest.lower {f : BooleanFunction n} (h : CircuitTest B k s f) :
    s < size f := lt_of_not_ge (Separates.escapes h)

theorem circuit_converse {f : BooleanFunction n} (hB : 0 < B) (hr : Resolves n B k)
    (h : reconstruction n B s < size f) : CircuitTest B k s f := by
  rcases empirical_alternative (small_card n s) hB hr f with ⟨v,rfl⟩|h'
  · exact False.elim (h.not_ge (ensemble_bound v))
  exact h'

theorem size_of_agreement {f g : BooleanFunction n} (hB : 0 < B) (hr : Resolves n B k)
    (h : Agreement f g (2*k)) : size f ≤ reconstruction n B (size g) := by
  by_contra! hf
  exact Separates.disagrees (circuit_converse hB hr hf) (g := g) le_rfl h

end QGCT.Moments
