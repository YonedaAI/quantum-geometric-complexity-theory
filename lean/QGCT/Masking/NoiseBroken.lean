module

public import QGCT.Masking.NoiseWitness

/-!
# Exact entry loss from a broken translation symmetry

Probe pairs at the displacement in question. Their products are
translates of a sign invariant under that displacement. If the
target breaks the symmetry, a product of at most k such signs
yields raw moment discrepancy at least 4k when 2k ≤ 2^n.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Noise

variable {n k m : ℕ} {f g : BooleanFunction n} {v : BitString n} {b : Bool} {ε : ℝ}

def defect (f : BooleanFunction n) (v : BitString n) (b : Bool) (x : BitString n) :=
  zs (f x) * zs (f (shift v x)) * zs b

theorem defect_iff (f : BooleanFunction n) (v : BitString n) (b : Bool) (x : BitString n) :
    defect f v b x = 1 ↔ f (shift v x) = (f x ^^ b) := by
  unfold defect
  cases f x <;> cases f (shift v x) <;> cases b <;> decide

theorem defect_period (f : BooleanFunction n) (v : BitString n) (b : Bool) (x : BitString n) :
    defect f v b (shift v x) = defect f v b x := by
  rw [defect,shift_twice,defect,mul_comm (zs (f x))]

theorem defect_sq (f : BooleanFunction n) (v : BitString n) (b : Bool) (x : BitString n) :
    defect f v b x * defect f v b x = 1 := by
  simp [defect,← sq,mul_pow]

def paired (v : BitString n) (xs : Fin m → BitString n) : Fin (m+m) → BitString n :=
  Fin.append xs (fun i => shift v (xs i))

theorem defect_moment (f : BooleanFunction n) (v : BitString n) (b : Bool)
    (xs : Fin m → BitString n) :
    ∑ a, experiment (defect f v b) xs a = zs b ^ m * zmoment f (paired v xs) := by
  rw [zmoment,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [paired,Fin.prod_univ_add]
  have he (x) : shift a (shift v x) = shift v (shift a x) := by
    rw [shift_assoc,shift_assoc,shift_comm a v]
  simp only [experiment,defect,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Fin.append_left,Fin.append_right,he]
  rw [mul_comm]

theorem broken (hg : Symmetry g v b) (hf : ¬ Symmetry f v b) (hk : 2*k ≤ 2^n) :
    ∃ m ≤ k, ∃ xs : Fin (m+m) → BitString n,
      (4:ℝ)*k ≤ |((zmoment f xs - zmoment g xs : ℤ) : ℝ)| := by
  have hv : v ≠ origin n := by
    rintro rfl
    have hh := hg (origin n)
    rw [shift_origin] at hh
    have hx (x y : Bool) : x = (x ^^ y) → y = false := by decide +revert
    have hb : b = false := hx _ _ hh
    exact hf (fun x => by simp [hb])
  have hn : ∃ x, defect f v b x ≠ 1 := by
    by_contra! h
    exact hf (fun x => (defect_iff _ _ _ _).mp (h x))
  obtain ⟨m,hm,xs,he⟩ := amplify_full hv (defect_period f v b) (defect_sq f v b) hn hk
  have hh : zs b ^ m * zmoment g (paired v xs) = (2:ℤ)^n := by
    rw [← defect_moment]
    have h₁ (x) : defect g v b x = 1 := (defect_iff _ _ _ _).mpr (hg x)
    simp [experiment,h₁,BitString]
  rw [defect_moment] at he
  refine ⟨m,hm,paired v xs,?_⟩
  have hs : |zs b ^ m| = 1 := by cases b <;> simp [abs_pow]
  have h₁ : (4:ℤ)*k ≤ |zmoment f (paired v xs) - zmoment g (paired v xs)| := by
    rw [abs_sub_comm,← one_mul |zmoment g (paired v xs) - zmoment f (paired v xs)|,
      ← hs,← abs_mul,mul_sub,hh]
    exact le_trans (by omega) (le_abs_self _)
  exact_mod_cast h₁

theorem EvenClose.signedReadout (h : EvenClose f g k ε) (hk : 2*k ≤ 2^n)
    (he : ε < (4:ℝ)*k/2^n) : SignedReadout f g := by
  apply signedReadout_iff.mpr
  intro v b hg
  by_contra hf
  obtain ⟨m,hm,xs,hh⟩ := broken hg hf hk
  exact ((lt_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mp he).not_ge
    (hh.trans (h.lower (by omega) ⟨m,rfl⟩ xs))

theorem TVClose.signedReadout (h : TVClose f g (2*k) ε) (hk : 2*k ≤ 2^n)
    (he : ε < (2:ℝ)*k/2^n) : SignedReadout f g := by
  apply EvenClose.signedReadout (h.entries _ le_rfl) hk
  exact (mul_lt_mul_of_pos_left he (by norm_num : (0:ℝ) < 2)).trans_eq (by ring)

end Noise

end QGCT.Masking
