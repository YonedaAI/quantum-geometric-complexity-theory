module

public import QGCT.Masking.NoiseMachines

/-!
# Higher Boolean differences and their support

Degree below r means that every iterated difference of order r
vanishes, with arbitrary directions in the binary cube. No monomial
basis is needed. We record the minimum weight bound for this class.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n r q : ℕ} {f g : BooleanFunction n}

def combine (f g : BooleanFunction n) : BooleanFunction n := fun x => f x ^^ g x

def diff (f : BooleanFunction n) (v : BitString n) : BooleanFunction n :=
  combine f (translates f v)

def weight (f : BooleanFunction n) := #{x | f x = true}

def Low : ℕ → BooleanFunction n → Prop
  | 0, u => ∀ x, u x = false
  | r+1, u => ∀ v, Low r (diff u v)

def Rare (q : ℕ) : ℕ → BooleanFunction n → Prop
  | 0, u => weight u ≤ q
  | r+1, u => ∀ v, Rare q r (diff u v)

@[simp] theorem weight_combine (f g : BooleanFunction n) : weight (combine f g) = edits f g := by
  have he (u v : Bool) : (u ^^ v) = true ↔ u ≠ v := by decide +revert
  simp [weight,combine,he,edits]

@[simp] theorem weight_translate (f : BooleanFunction n) (v : BitString n) :
    weight (translates f v) = weight f := by
  unfold weight
  apply card_equiv (Rigidity.translate v)
  intro x
  rw [mem_filter,mem_filter,Rigidity.translate_apply,translates]
  simp

theorem weight_add (f g : BooleanFunction n) :
    weight (combine f g) ≤ weight f + weight g := by
  unfold weight
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  have he (u v : Bool) : (u ^^ v) = true → u = true ∨ v = true := by decide +revert
  simpa using he _ _ (mem_filter.mp hx).2

theorem diff_const (b : Bool) (v : BitString n) :
    diff (fun _ => b) v = emptyTable n := by funext; simp [diff,combine,translates,emptyTable]

theorem diff_combine (f g : BooleanFunction n) (v : BitString n) :
    diff (combine f g) v = combine (diff f v) (diff g v) := by
  funext x
  simp [diff,combine,translates,Bool.xor_left_comm,Bool.xor_comm]

theorem diff_translate (f : BooleanFunction n) (u v : BitString n) :
    diff (translates f u) v = translates (diff f v) u := by
  funext x
  simp only [diff,combine,translates,shift_assoc,shift_comm u v]

theorem diff_cocycle (f : BooleanFunction n) (u v : BitString n) :
    diff f (shift u v) = combine (diff f u) (translates (diff f v) u) := by
  funext x
  simp [diff,combine,translates,shift_assoc,shift_comm v u]

theorem Low.const (r : ℕ) (b : Bool) : Low (r+1) (fun _ : BitString n => b) := by
  induction r generalizing b with
  | zero => intro v x; rw [diff_const]; rfl
  | succ r ih => intro v; rw [diff_const]; exact ih false

theorem Low.add (h : Low r f) (h' : Low r g) : Low r (combine f g) := by
  induction r generalizing f g with
  | zero => intro x; simp [combine,h x,h' x]
  | succ r ih => intro v; rw [diff_combine]; exact ih (h v) (h' v)

theorem Low.translate (h : Low r f) (u : BitString n) : Low r (translates f u) := by
  induction r generalizing f with
  | zero => intro x; exact h _
  | succ r ih => intro v; rw [diff_translate]; exact ih (h v)

theorem Low.mono (h : Low r f) : Low (r+1) f := by
  intro v
  exact h.add (h.translate v)

theorem Low.constant (h : Low 1 f) (x : BitString n) : f x = f (origin n) := by
  have hh := h x (origin n)
  have he (u v : Bool) : (u ^^ v) = false → v = u := by decide +revert
  simpa [translates] using he _ _ hh

theorem Low.zero_of_light (h : Low (r+1) f) (hw : 2^r * weight f < 2^n) :
    ∀ x, f x = false := by
  induction r generalizing f with
  | zero =>
    intro x
    by_contra hn
    have he (y) : f y = true := by rw [h.constant,← h.constant x]; exact Bool.eq_true_of_not_eq_false hn
    simp [weight,he,BitString] at hw
  | succ r ih =>
    have he : Low 1 f := by
      intro v
      have hm : weight (diff f v) ≤ 2 * weight f := by
        rw [two_mul]
        simpa [diff] using weight_add f (translates f v)
      apply ih (h v)
      rw [pow_succ,mul_assoc] at hw
      exact (Nat.mul_le_mul_left _ hm).trans_lt hw
    intro x
    by_contra hn
    have hh (y) : f y = true := by rw [he.constant,← he.constant x]; exact Bool.eq_true_of_not_eq_false hn
    have hl : 2^n ≤ weight f := by simp [weight,hh,BitString]
    exact hw.not_ge (hl.trans (Nat.le_mul_of_pos_left _ (by positivity)))

end Noise

end QGCT.Masking
