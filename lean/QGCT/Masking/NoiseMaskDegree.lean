module

public import QGCT.Masking.NoiseFieldDegree

/-!
# Bounding the Boolean degree of the odd-power mask

For e+1 below 2^(r+1), the binary exponent e omits at least one
of its r+1 bits. Its power of a linear field word has Boolean degree
at most r. The coefficient word adds at most one degree.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n r m e k : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
  {l : BitString n → K}

theorem linear_pow (hl : ∀ v x, l (shift v x) = l x + l v) (he : e < 2^r) :
    FieldLow (r+1) (fun x => l x ^ e) := by
  induction r generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simpa [h] using (FieldLow.const (n := n) 0 (1:K))
  | succ r ih =>
    rw [pow_succ] at he
    rcases Nat.even_or_odd e with ⟨a,ha⟩|⟨a,ha⟩
    · have hh := (ih (e := a) (by omega)).square.mono
      rw [show e = a * 2 by omega]
      simpa only [pow_mul] using hh
    have hh := (ih (e := a) (by omega)).square.mul_linear hl
    rw [show e = a * 2 + 1 by omega]
    simpa only [pow_succ',pow_mul] using hh

theorem linear_pow_missing (hl : ∀ v x, l (shift v x) = l x + l v)
    (he : e+1 < 2^(r+1)) : FieldLow (r+1) (fun x => l x ^ e) := by
  induction r generalizing e with
  | zero =>
    norm_num at he
    exact linear_pow hl (by omega)
  | succ r ih =>
    rw [pow_succ _ (r+1)] at he
    rcases Nat.even_or_odd e with ⟨a,ha⟩|⟨a,ha⟩
    · have hh := (linear_pow hl (r := r+1) (e := a) (by omega)).square
      rw [show e = a * 2 by omega]
      simpa only [pow_mul] using hh
    have hh := (ih (e := a) (by omega)).square.mul_linear hl
    rw [show e = a * 2 + 1 by omega]
    simpa only [pow_succ',pow_mul] using hh

theorem oddBit_degree (b : BinaryBasis m K) (j : Fin m) (hk : k < 2^r) :
    Low (r+2) (oddBit b j k) := by
  let y := fun x => encode b (argumentWord k m x)
  have hy (v x) : y (shift v x) = y x + y v := encode_shift b _ _
  let t := fun i : Fin k => fun x => coefficients b k x i * y x ^ (2*i.val+1)
  have ht (i : Fin k) : FieldLow (r+2) (t i) := by
    have he : 2*i.val+1+1 < 2^(r+1) := by rw [pow_succ];omega
    have hl (v x) : coefficients b k (shift v x) i = coefficients b k x i + coefficients b k v i :=
      congrFun (coefficients_shift b v x) i
    exact (linear_pow_missing hy he).mul_linear (l := fun x => coefficients b k x i) hl
  exact (FieldLow.sum univ t (fun i _ => ht i)).coordinate b j

theorem Low.pullback {f : BooleanFunction n} (h : Low r f) (u : BitString m → BitString n)
    (hu : ∀ v x, u (shift v x) = shift (u v) (u x)) : Low r (f ∘ u) := by
  induction r generalizing f with
  | zero => exact fun _ => h _
  | succ r ih =>
    intro v
    have he : diff (f ∘ u) v = diff f (u v) ∘ u := by
      funext; simp [diff,combine,translates,hu]
    rw [he]
    exact ih (h _)

theorem Low.pad {f : BooleanFunction n} (h : Low r f) (p : ℕ) : Low r (Masking.pad p f) :=
  h.pullback (front n p) (fun _ _ => rfl)

end Noise

end QGCT.Masking
