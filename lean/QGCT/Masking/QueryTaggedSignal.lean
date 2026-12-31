module

public import QGCT.Masking.QueryTaggedRows

/-!
# Exact identity for the signed observation over all hidden shifts

Once the random leading bits are summed away, each remaining term
pairs the anchor label from the first channel with a score on an XOR
of translates of the second.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Tagged

open Coherent.Dense (Tuples distance)
open Coherent.Dense.Quadratic (Sparse)
open Cycles (row observed)

variable {n c k q : ℕ} {P : BooleanFunction n → ℝ}

def signal (P : BooleanFunction n → ℝ) (u v : BooleanFunction n) (c : ℕ) :=
  ∑ a : Tuples n c, label u a * P (row v c a)

theorem average (hP : ∀ v : BooleanFunction n, ∀ b : Bool, P (fun x => b ^^ v x) = P v)
    (u v : BooleanFunction n) (c : ℕ) :
    ∑ y : Tuples (n+2) c, sign (row (table u v) c y (anchor n)) *
      P (read (row (table u v) c y)) = 2^c * signal P u v c := by
  rw [← Equiv.sum_comp (split n c),Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,split,Equiv.coe_fn_mk]
  have he (s r : BitString c) (a : Tuples n c) :
      P (read (row (table u v) c (full s r a))) =
      P (read (row (table u v) c (full s (origin c) a))) := by
    obtain ⟨b,hb⟩ := read_same u v s r a
    rw [hb,hP]
  apply Eq.trans (sum_congr rfl fun s _ => sum_comm (s := (univ : Finset (BitString c))))
  simp only [he,← sum_mul,anchor_sum]
  rw [sum_eq_single_of_mem (origin c) (mem_univ _)]
  · simp [read_zero,signal,mul_sum,mul_assoc]
  intro s _ hs
  simp [hs]

theorem average_exp {E F : Experiment (n+2) (k+1)}
    (hP : ∀ v : BooleanFunction n, ∀ b : Bool, P (fun x => b ^^ v x) = P v)
    (h : ∀ f, E.accept f - F.accept f = sign (f (anchor n)) * P (read f))
    (u v : BooleanFunction n) (c : ℕ) :
    observed E (table u v) c - observed F (table u v) c = 2^c * signal P u v c := by
  simp only [observed,← sum_sub_distrib,h]
  exact average hP u v c

def Detected (c k q : ℕ) (g f : BooleanFunction n) :=
  ∃ E : Experiment n k, Sparse E q (fun _ => 0) ∧ 1/(2:ℝ)^n < distance E c g f

theorem Signed.detect (h : Signed n k q P) {u u' v : BooleanFunction n}
    (hg : 2*(2^(n+2))^c < 2^(n+2)*2^c*|signal P u v c - signal P u' v c|) :
    Detected c (k+1) (q+3) (table u v) (table u' v) := by
  obtain ⟨hP,E,F,hE,hF,he⟩ := h
  by_contra hn
  have hd (A : Experiment (n+2) (k+1)) (ha : Sparse A (q+3) (fun _ => 0)) :
      (2:ℝ)^(n+2) * |observed A (table u v) c - observed A (table u' v) c|
        ≤ (2^(n+2))^c := by
    have hh : distance A c (table u v) (table u' v) ≤ 1/(2:ℝ)^(n+2) :=
      le_of_not_gt fun h' => hn ⟨A,ha,h'⟩
    rw [distance,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at hh
    exact hh
  have hw : 2^c*(signal P u v c - signal P u' v c) =
      (observed E (table u v) c - observed E (table u' v) c) -
      (observed F (table u v) c - observed F (table u' v) c) := by
    rw [mul_sub,← average_exp hP he,← average_exp hP he]
    ring
  rw [mul_assoc,← abs_of_pos (by positivity : 0 < (2:ℝ)^c),← abs_mul,hw] at hg
  have ht := hg.trans_le (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))
  linarith only [ht,hd E hE,hd F hF]

end Coherent.Tagged

end QGCT.Masking
