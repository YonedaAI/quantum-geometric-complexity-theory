module

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting exceptional symbols in an injective code

Each coordinate has a default symbol and an arbitrary correction
alphabet. Give a default symbol weight L and a correction weight one.
A weighted count and AM–GM bound the average number of corrections.
The resulting inequality uses only natural numbers.
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SparseCode

variable {X P : Type*} [Fintype X] [Fintype P] {A : P → Type*} [∀ p, Fintype (A p)]

def hits (f : (p : P) → Option (A p)) : ℕ := by
  classical
  exact (univ.filter fun p => f p = none).card

def misses (f : (p : P) → Option (A p)) := Fintype.card P - hits f

omit [∀ p, Fintype (A p)] in
lemma hits_add_misses (f : (p : P) → Option (A p)) : hits f + misses f = Fintype.card P :=
  Nat.add_sub_of_le (card_le_univ _)

/-- Default weights can be different at every coordinate. -/
theorem weighted (f : X → (p : P) → Option (A p)) (hi : Function.Injective f)
    (L : P → ℕ) :
    ∑ x, ∏ p, (if (f x p).isSome then 1 else L p) ≤ ∏ p, (L p + Fintype.card (A p)) := by
  classical
  let w (p : P) (a : Option (A p)) := if a.isSome then 1 else L p
  have he : (∏ p, (L p + Fintype.card (A p))) = ∑ a : (p : P) → Option (A p), ∏ p, w p (a p) := by
    rw [← Fintype.prod_sum]
    apply prod_congr rfl
    intro p _
    simp [Fintype.sum_option,w]
  rw [he]
  exact sum_le_sum_of_injOn f hi.injOn (subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)

theorem kraft (f : X → (p : P) → Option (A p)) (hi : Function.Injective f)
    {B : ℕ} (hb : ∀ p, Fintype.card (A p) ≤ B) (L : ℕ) :
    ∑ x, L ^ hits (f x) ≤ (L+B) ^ Fintype.card P := by
  classical
  apply le_trans _ ((weighted f hi (fun _ => L)).trans
    (prod_le_pow_card _ _ _ (fun p _ => Nat.add_le_add_left (hb p) L) |>.trans_eq
      (by rw [card_univ])))
  apply sum_le_sum
  intro x _
  unfold hits
  rw [← prod_const,prod_filter]
  apply le_of_eq
  apply prod_congr rfl
  intro p _
  cases (f x p) <;> simp

lemma amgm [Nonempty X] (z : X → ℕ) :
    Fintype.card X ^ Fintype.card X * ∏ x, z x ≤ (∑ x, z x) ^ Fintype.card X := by
  have hp : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := Real.geom_mean_le_arith_mean univ (fun _ : X => (1:ℝ)) (fun x => (z x : ℝ))
    (by intros; norm_num) (by simpa using hp) (fun _ _ => by positivity)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,one_mul,Real.rpow_one] at h
  have h' := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) h (Fintype.card X)
  rw [Real.rpow_inv_natCast_pow (by positivity) Fintype.card_pos.ne',div_pow,
    le_div_iff₀ (by positivity),mul_comm] at h'
  exact_mod_cast h'

private lemma redundancy {B L r : ℕ} (hp : 0 < L) (hr : 2*r*B ≤ L) :
    (L+B)^r ≤ 2*L^r := by
  have h (k : ℕ) : L*(L+B)^k ≤ L^(k+1)+k*B*(L+B)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ha := Nat.mul_le_mul_right (L+B) ih
      have hb := Nat.mul_le_mul_right B (Nat.pow_le_pow_left (Nat.le_add_right L B) (k+1))
      simp only [pow_succ] at ha hb ⊢
      linarith only [ha,hb]
  have ha := h r
  rw [pow_succ] at ha
  apply Nat.le_of_mul_le_mul_left _ hp
  linarith only [ha,Nat.mul_le_mul_right ((L+B)^r) hr]

/-- With a t-bit default alphabet, charge one unit of redundancy per
r coordinates, and t units per actual correction. This bounds the
*mean* correction count under the uniform distribution on X. -/
theorem entropy (f : X → (p : P) → Option (A p)) (hi : Function.Injective f)
    {N B t r : ℕ} (hx : Fintype.card X = 2^N)
    (hb : ∀ p, Fintype.card (A p) ≤ B) (hr : 2*r*B ≤ 2^t) :
    r*N*Fintype.card X ≤ Fintype.card P*Fintype.card X + r*t*∑ x, misses (f x) := by
  let _ : Nonempty X := Fintype.card_pos_iff.mp (hx.symm ▸ (show 0 < 2^N by positivity))
  let U := Fintype.card X
  let T := Fintype.card P
  have h₀ := amgm (fun x => (2^t : ℕ) ^ hits (f x))
  rw [prod_pow_eq_pow_sum] at h₀
  have h₁ := h₀.trans (Nat.pow_le_pow_left (kraft f hi hb (2^t)) U)
  have h₂ := Nat.pow_le_pow_left h₁ r
  rw [← pow_mul (2^t+B) T U,← pow_mul (2^t+B) (T*U) r,Nat.mul_comm (T*U),pow_mul] at h₂
  have h₃ := h₂.trans (Nat.pow_le_pow_left (redundancy (by positivity) hr) (T*U))
  have h₄ : (2:ℕ)^((N*U+t*∑ x, hits (f x))*r) ≤ 2^((1+t*r)*(T*U)) := by
    rw [pow_mul,pow_add,pow_mul,← hx,pow_mul,pow_mul,pow_add,pow_one,pow_mul 2 t r]
    exact h₃
  have he : (∑ x, hits (f x)) + (∑ x, misses (f x)) = U*T := by
    rw [← sum_add_distrib]
    simp [hits_add_misses,U,T]
  change r*N*U ≤ T*U + _
  linarith only [(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₄,
    congrArg (fun k => r*t*k) he]

end QGCT.Quantum.SparseCode
