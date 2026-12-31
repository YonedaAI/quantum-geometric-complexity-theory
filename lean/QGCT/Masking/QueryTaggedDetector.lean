module

public import QGCT.Masking.QueryTaggedOverlap

/-!
# One sparse experiment for all edits in a fixed set of positions

Set M equal to the number of addresses in a single channel. The
experiment has c+1 calls and support at most a constant depending on c
times m M^(c−1). It can depend on the original tables and the envelope
of 2m candidate edits. The same experiment works for all m-edits there.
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

variable {n c d q m : ℕ} {P : BooleanFunction n → ℝ}
    {T : Finset (BitString n)} {u u' v : BooleanFunction n}

theorem difference {E : Experiment (n+2) (c+1)}
    (hP : ∀ v : BooleanFunction n, ∀ b : Bool, P (fun x => b ^^ v x) = P v)
    (h : ∀ f, E.accept f = (1 + sign (f (anchor n)) * P (read f))/2)
    (u u' v : BooleanFunction n) :
    2 * (observed E (table u v) c - observed E (table u' v) c) =
      2^c * (signal P u v c - signal P u' v c) := by
  simp only [observed,h,← sum_div,sum_add_distrib,average hP]
  ring

theorem affected (hc : 0 < c) (ht : #T = 2*m)
    (hf : Confined T u' u) (he : edits u' u = m)
    (hp : ∀ b v, 0 ≤ deficit P b v)
    (hl : ∑ a ∈ pool T c, deficit P (marked u a) (row v c a) ≤ (m:ℝ)*(2^n)^(c-1)/2) :
    (m:ℝ)*(2^n)^(c-1) ≤ signal P u v c - signal P u' v c := by
  have hh : 2*edits u' u ≤ 2^n := by
    rw [he,← ht,← rows]
    exact card_le_univ T
  have ha : (m:ℝ)*(2^n)^(c-1) ≤ #(changed u u' c) := by
    rw [← he]
    exact_mod_cast changed_lower hc hh
  have hu := (sum_le_sum_of_subset_of_nonneg (hf.subset c) (fun a _ _ =>
    hp (marked u a) (row v c a))).trans hl
  rw [signal_sub]
  linarith only [hu,ha]

def gap (n c m : ℕ) := (m:ℝ)/(2^(c+1)*2^n)

def Uniform (T : Finset (BitString n)) (u v : BooleanFunction n) (m c q : ℕ) :=
  ∃ E : Experiment (n+2) (c+1), Sparse E q (fun _ => 0) ∧
    ∀ u', Confined T u' u → edits u' u = m →
      gap n c m ≤ distance E c (table u v) (table u' v)

theorem detector (hc : 0 < c) (hm : 0 < m) (ht : #T = 2*m)
    (hg : Oscillation.Good d v) (hd : 2*c ≤ d)
    (hr : 4*c*(8*c)^2*m*Oscillation.mass n d ^ c ≤ 2^n)
    (hq : samples n c m ≤ 2^q) (u : BooleanFunction n) : Uniform T u v m c (q+3) := by
  have hl : 0 < samples n c m := by unfold samples;positivity
  have hh := samples_large hc ht
  obtain ⟨P,hP,hp,ha,E,hE,he⟩ := fitted (fun a : pool T c => row v c a.val)
    (fun a : pool T c => marked u a.val) c hl
    (fun i j h => opposite_bias (a:=i.val) (b:=j.val) (u:=u) h hg hd hl (samples_le hc hr))
    (by positivity) hh.1 hq
  have hw : ∑ a ∈ pool T c, deficit P (marked u a) (row v c a) ≤ (m:ℝ)*(2^n)^(c-1)/2 := by
    rw [← sum_coe_sort]
    exact ha.trans hh.2
  refine ⟨E,hE,fun u' hf h' => ?_⟩
  have hs := affected hc ht hf h' hp hw
  have hu := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2:ℝ)^c)
  rw [← difference hP he] at hu
  rw [distance,le_div_iff₀ (by positivity)]
  apply le_trans _ (le_abs_self _)
  have ha : 2 * (gap n c m * (2^(n+2))^c) = 2^c * ((m:ℝ)*(2^n)^(c-1)) := by
    rw [gap,pow_add 2 n 2,mul_pow,Dense.swapped 2 2 c,pow_succ 2 c,
      show ((2:ℝ)^n)^c = 2^n * (2^n)^(c-1) by rw [← pow_succ',Nat.sub_add_cancel hc]]
    field_simp
  linarith only [hu,ha]

theorem beats (n : ℕ) (hm : 2^c ≤ m) : 1/(2:ℝ)^(n+2) < gap n c m := by
  have ht : (2:ℝ)^c ≤ m := by exact_mod_cast hm
  rw [gap,pow_add 2 n 2,pow_succ 2 c,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2:ℝ)^n),
    show 0 < (2:ℝ)^n * 2^c by positivity]

end Coherent.Tagged

end QGCT.Masking
