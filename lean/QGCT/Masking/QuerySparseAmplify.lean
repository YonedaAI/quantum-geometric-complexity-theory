module

public import QGCT.Masking.QuerySparseSlice

/-!
# Amplification before support compression

A single slice test can be moved to any chosen values of the first
translation. Independent disjunction covers disjoint slices. Only
a square root of the enlargement is lost to the rank budget.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments
open Noise (combine emptyTable)
open scoped Classical

namespace Coherent.Sparsify

open Cycles (row energy observed)
open Fingerprint
open Coherent.Dense (mask mask_char mask_size Tuples)
open Coherent.Dense.Quadratic (Sparse)

variable {n m l c k t s q D B r : ℕ} {f g u : BooleanFunction n}
    {z : Fin m → BitString n} {δ ε : ℝ}
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem many_slices (x : Fin r → BitString n) (P : Probe n) {y : BitString n}
    (hp : (((2:ℝ)^n)^l)/2 ≤ sliceSum P f l y)
    (hg : ∀ b, P.score (row g (l+1) b) ≤ 2*δ) :
    ∃ Q : Probe n, Q.k = r * P.k ∧
      (r:ℝ)*((2:ℝ)^n)^l/2 ≤ ∑ i, sliceSum Q f l (x i) ∧
      ∀ b, Q.score (row g (l+1) b) ≤ r*(2*δ) := by
  let A := fun i => P.shifted (shift (x i) y)
  obtain ⟨Q,hk,h₁,h₂⟩ := Probe.many A
  refine ⟨Q,by simpa only [A,Probe.shifted,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    using hk,?_,fun b => (h₂ _).trans ?_⟩
  · have hi (i : Fin r) : (((2:ℝ)^n)^l)/2 ≤ sliceSum Q f l (x i) := by
      have he : sliceSum (A i) f l (x i) = sliceSum P f l y := by
        unfold A
        rw [shift_slice,shift_comm _ (x i),shift_twice]
      exact (hp.trans_eq he.symm).trans (sum_le_sum fun j _ => h₁ i _)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_assoc] using
      sum_le_sum (s := univ) fun i _ => hi i
  have hu (i : Fin r) : (A i).score (row g (l+1) b) ≤ 2*δ := by
    unfold A
    rw [Probe.shifted_score,shift_row]
    exact hg _
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun i _ => hu i

theorem pooled_frame (P : Probe n) (x : Fin r ↪ BitString n) (hk : P.k ≤ t)
    (hp : (r:ℝ)*((2:ℝ)^n)^l/2 ≤ ∑ i, sliceSum P f l (x i))
    (hg : ∀ b, P.score (row g (l+1) b) ≤ r*(2*δ))
    (hd : δ * 2^n ≤ 1/16) :
    ∃ E : ListFrame n t P.I (Space n (Bool × P.I)), E.S = (fun i => mask (P.Z i)) ∧
      E.energy ≤ r*(((2:ℝ)^n)^l) ∧ r*(((2:ℝ)^n)^l)/8 ≤
        E.cross (ListFrame.contrast (row f (l+1)) (row g (l+1))) E := by
  obtain ⟨A,ha,hb,he⟩ := P.realize
  let U (p : Fin r × Tuples n l) : Tuples n (l+1) := Fin.cons (x p.1) p.2
  have hi : Function.Injective U := by
    rintro ⟨i,b⟩ ⟨j,b'⟩ h
    obtain ⟨h₁,h₂⟩ := Fin.cons_inj.mp h
    exact Prod.ext (x.injective h₁) h₂
  have hc : Fintype.card (Fin r × Tuples n l) = r*(2^n)^l := by simp [Tuples]
  have hn : ∑ j, P.score (row g (l+1) j) ≤ r*(((2:ℝ)^n)^l)/8 := by
    refine le_trans (sum_le_sum (s := univ) fun i _ => hg i) ?_
    simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (r:ℝ)*((2:ℝ)^n)^l)]
  unfold sliceSum at hp
  have hh := ListFrame.select_frame (row f (l+1)) (row g (l+1)) U hi
    (fun i => mask (P.Z i)) (fun i => (mask_size _).trans hk) ha hb
    (by simpa only [he,hc,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Fintype.sum_prod_type,U]
      using hp)
    (by simpa only [he,hc,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hn)
  simpa only [hc,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hh

theorem probe_bound (P : Probe n) (x : Fin r ↪ BitString n) (hk : P.k ≤ t)
    (hp : (r:ℝ)*((2:ℝ)^n)^l/2 ≤ ∑ i, sliceSum P f l (x i))
    (hg : ∀ b, P.score (row g (l+1) b) ≤ r*(2*δ))
    (hd : δ * 2^n ≤ 1/16) (hs : 0 < s) (hr : s ≤ r*(2^n)^l) (hq : s ≤ 2^q) :
    ∃ F : Experiment n t, Sparse F (q+4) (fun _ => 0) ∧
      Real.sqrt (s/(r*((2:ℝ)^n)^l)) * (r*((2:ℝ)^n)^l) ≤
        16384 * |observed F f (l+1) - observed F g (l+1)| := by
  obtain ⟨E,_,he,hc⟩ := pooled_frame P x hk hp hg hd
  have hR : (0:ℝ) < r*((2:ℝ)^n)^l := by exact_mod_cast hs.trans_le hr
  obtain ⟨F,hF,hh⟩ := E.compress_test E _
    (lt_of_lt_of_le (by positivity) hc) he hs (by exact_mod_cast hr) hq
  refine ⟨F,hF,?_⟩
  have hl := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg (s/(r*((2:ℝ)^n)^l)))
  change _ ≤ 16384 * |ListFrame.contrast (row f (l+1)) (row g (l+1)) F.accept|
  linarith only [hl,hh]

theorem amplified [NeZero m] (f : BooleanFunction n) (a : Fin 2 → BitString n)
    (hd : 0 < δ) (hd' : δ * 2^n ≤ 1/16) (ht : r*k ≤ t) (hw : r ≤ 2^n)
    (h : energy (l+1+(l+1)) k (row f 2 a) z g ≤ δ^2*(m:ℝ)^(2*k))
    (hs : 0 < s) (hr : s ≤ r*(2^n)^l) (hq : s ≤ 2^q) :
    ∃ F : Experiment n t, Sparse F (q+4) (fun _ => 0) ∧
      Real.sqrt (s*r/((2:ℝ)^n)^l) ≤ 16384 * 2^n * Dense.distance F (l+1) g f := by
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card (BitString n) by simpa using hw)
  obtain ⟨P,y,hP,hf,hg⟩ := one_slice f a hd h
  obtain ⟨Q,hQ,hu,hv⟩ := many_slices x P hf hg
  obtain ⟨F,hF,hh⟩ := probe_bound (t := t) Q x (by rwa [hQ,hP]) hu hv hd' hs hr hq
  have hp : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h,hs.ne'] at hr
  have he : Real.sqrt (s*r/((2:ℝ)^n)^l) =
      Real.sqrt (s/(r*((2:ℝ)^n)^l)) * (r:ℝ) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨F,hF,?_⟩
  rw [he,Dense.distance,abs_sub_comm,pow_succ,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^n)]

end Coherent.Sparsify

end QGCT.Masking
