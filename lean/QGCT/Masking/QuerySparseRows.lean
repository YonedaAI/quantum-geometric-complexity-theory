module

public import QGCT.Masking.QuerySparseFamily
public import QGCT.Masking.QueryTaggedScore

/-!
# A small support detector for the XOR of independent translated rows

A derivative pair of the target induces a perfect pairing on two
slices of the translation tuples. Comparing a reference test with its
masked companion selects one slice with large total acceptance.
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
open Free (probes)
open Coherent.Dense.Quadratic (Sparse)

variable {n m l c k t s q D B : ℕ} {f g u : BooleanFunction n}
    {z : Fin m → BitString n} {δ ε : ℝ}

abbrev Branches (n k m : ℕ) := Space n (Bool × (Fin k → Fin m))

theorem split_effect [NeZero m] (hd : 0 < δ)
    (h : energy (c+c) k u z g ≤ δ^2*(m:ℝ)^(2*k)) :
    ∃ A : Module.End ℂ (Branches n k m), A.IsSymmetric ∧ IsEffect A ∧
      (∀ a, 1-δ ≤ prob A (probes z k (row g c a))) ∧
      ∀ b, prob A (probes z k (combine u (row g c b))) ≤ δ := by
  let v := fun a => probes z k (row g c a)
  refine ⟨Free.test v hd,Free.test_symm v hd,Free.test_valid v hd,fun a => ?_,fun b => ?_⟩
  · exact Free.test_member v hd a ((Free.prepared z le_rfl).norm _)
  apply le_of_mul_le_mul_left _ hd
  rw [← sq]
  apply (Free.test_lower v hd _).trans
  apply (Free.partial_energy z k u g b).trans
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  exact (div_le_iff₀ (by positivity)).mpr h

theorem turn [NeZero m] (f : BooleanFunction n) (a : Fin 2 → BitString n)
    (hd : 0 < δ) (h : energy (l+1+(l+1)) k (row f 2 a) z g ≤ δ^2*(m:ℝ)^(2*k)) :
    ∃ (P : Module.End ℂ (Branches n k m)) (u : BooleanFunction n) (x : BitString n),
      P.IsSymmetric ∧ IsEffect P ∧
      (((2:ℝ)^n)^l)/2 ≤ ∑ b : Fin l → BitString n,
        prob P (probes z k (combine u (row f (l+1) (Fin.cons x b)))) ∧
      ∀ b, prob P (probes z k (combine u (row g (l+1) b))) ≤ δ := by
  obtain ⟨A,ha,hb,hg,hu⟩ := split_effect hd h
  have hz (y : BooleanFunction n) : combine (emptyTable n) y = y := by
    funext i
    simp [combine,emptyTable]
  have hr (b : Fin l → BitString n) :
      combine (row f 2 a) (row f (l+1) (Fin.cons (a 0) b)) =
        row f (l+1) (Fin.cons (a 1) b) := by
    simpa only [hz,row,Fin.cons_zero,Fin.cons_succ] using
      (Free.row_shift f a (emptyTable n) (row f l b)).symm
  by_cases hh : (((2:ℝ)^n)^l)/2 ≤ ∑ b : Fin l → BitString n,
      prob A (probes z k (combine (row f 2 a) (row f (l+1) (Fin.cons (a 0) b))))
  · exact ⟨A,row f 2 a,a 0,ha,hb,hh,hu⟩
  refine ⟨1 - A,emptyTable n,a 1,LinearMap.IsSymmetric.one.sub ha,hb.compl,?_,fun b => ?_⟩
  · simp only [hr] at hh
    simp only [hz,prob_compl,(Free.prepared z le_rfl).norm,one_pow,sum_sub_distrib,sum_const,
      card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,
      Nat.cast_ofNat,mul_one]
    linarith only [hh]
  rw [hz,prob_compl,(Free.prepared z le_rfl).norm,one_pow]
  linarith only [hg b]

theorem detect [NeZero m] (f : BooleanFunction n) (a : Fin 2 → BitString n)
    (hd : 0 < δ) (hd' : δ * 2^n ≤ 1/8) (ht : k ≤ t)
    (h : energy (l+1+(l+1)) k (row f 2 a) z g ≤ δ^2*(m:ℝ)^(2*k))
    (hs : 0 < s) (hr : s ≤ (2^n)^l) (hq : s ≤ 2^q) :
    ∃ F : Experiment n t, Sparse F (q+4) (fun _ => 0) ∧
      Real.sqrt (s/((2:ℝ)^n)^l) ≤ 16384 * 2^n * Dense.distance F (l+1) g f := by
  obtain ⟨P,u,x,ha,hb,hf,hg⟩ := turn f a hd h
  let U := fun b : Fin l → BitString n => (Fin.cons x b : Fin (l+1) → BitString n)
  have hi : Function.Injective U := by
    intro b b' hh
    funext i
    simpa only [U,Fin.cons_succ] using congrFun hh i.succ
  have hc : Fintype.card (Fin l → BitString n) = (2^n)^l := by simp
  have hn : ∑ j, prob P (probes z k (combine u (row g (l+1) j))) ≤
      (((2:ℝ)^n)^l)/8 := by
    refine le_trans (sum_le_sum (s := univ) fun i _ => hg i) ?_
    simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ ((2:ℝ)^n)^l)]
  obtain ⟨F,hF,hb⟩ := ListFrame.distinguish
    (fun b => combine u (row f (l+1) b)) (fun b => combine u (row g (l+1) b)) U hi
    (fun w : Fin k → Fin m => Dense.mask (z ∘ w)) (fun w => (Dense.mask_size _).trans ht)
    ha hb (by simpa only [hc,Nat.cast_pow,Nat.cast_ofNat,U,probes] using hf)
    (by simpa only [hc,Nat.cast_pow,Nat.cast_ofNat,probes] using hn) hs (by rwa [hc]) hq
  refine ⟨Free.masked F u,Tagged.sparse_masked hF u,?_⟩
  rw [Dense.distance,abs_sub_comm,observed,observed,pow_succ,← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  simp only [Free.masked_eval]
  rw [hc] at hb
  push_cast at hb
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (2:ℝ)^n)]

end Coherent.Sparsify

end QGCT.Masking
