module

public import QGCT.Masking.QueryFreeList

/-!
# Low cross energy separates a row family from its known XOR image

One binary experiment works for all rows of the reference table.
Its companion applies the same experiment after a known XOR change
to the input. Both have exactly the same query count.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments Noise
open scoped Classical

namespace Coherent.Free

open Cycles (row energy)

variable {n m c k t : ℕ} {z : Fin m → BitString n} {u g : BooleanFunction n} {δ : ℝ}

theorem partial_energy [NeZero m] (z : Fin m → BitString n) (k : ℕ) (u g : BooleanFunction n)
    (b : Fin c → BitString n) :
    (∑ a, ‖inner ℂ (probes z k (row g c a)) (probes z k (combine u (row g c b)))‖^2) ≤
      energy (c+c) k u z g / (m:ℝ)^(2*k) := by
  have hi : Function.Injective (fun a : Fin c → BitString n => Fin.append a b) := by
    intro a a' h
    funext i
    simpa only [Fin.append_left] using congrFun h (Fin.castAdd c i)
  let F (a : Fin (c+c) → BitString n) := correlation u z (row g (c+c) a) (origin n) ^ (2*k)
  have hh : ∑ a ∈ univ.image (fun a : Fin c → BitString n => Fin.append a b), F a ≤
      ∑ a, F a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (even_two_mul k).pow_nonneg _)
  rw [sum_image hi.injOn] at hh
  simp only [cross,← sum_div]
  exact div_le_div_of_nonneg_right hh (by positivity)

def Splits (E : Experiment n t) (g u : BooleanFunction n) (c : ℕ) (δ : ℝ) :=
  (∀ a, 1-δ ≤ E.accept (row g c a)) ∧ ∀ b, E.accept (combine u (row g c b)) ≤ δ

theorem separate [NeZero m] (hk : k ≤ t) (hd : 0 < δ)
    (h : energy (c+c) k u z g ≤ δ^2*(m:ℝ)^(2*k)) :
    ∃ E : Experiment n t, Splits E g u c δ := by
  let v := fun a => probes z k (row g c a)
  obtain ⟨E,hE⟩ := (prepared z hk).test (test_symm v hd) (test_valid v hd)
  refine ⟨E,fun a => ?_,fun b => ?_⟩
  · rw [hE]
    exact test_member v hd a ((prepared z hk).norm _)
  rw [hE]
  apply le_of_mul_le_mul_left _ hd
  rw [← sq]
  apply (test_lower v hd _).trans
  apply (partial_energy z k u g b).trans
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  exact (div_le_iff₀ (by positivity)).mpr h

def masked (E : Experiment n k) (u : BooleanFunction n) : Experiment n k :=
  { E with U := E.around u }

theorem masked_eval (E : Experiment n k) (u f : BooleanFunction n) :
    (masked E u).accept f = E.accept (combine u f) := by
  have he : combine u (combine u f) = f := by funext; simp [combine]
  have ht := E.relative u (combine u f) k
  rw [he] at ht
  exact congrArg (prob E.A) ht

theorem valid (E : Experiment n k) (f : BooleanFunction n) :
    0 ≤ E.accept f ∧ E.accept f ≤ 1 := by
  have hh := E.effect (queryRun E.x E.U (bitOracle E.Z f) k)
  rw [queryRun_norm,E.unit,one_pow] at hh
  exact hh

def contrast (E : Experiment n k) (u f : BooleanFunction n) :=
  E.accept f - E.accept (combine u f)

theorem contrast_upper (E : Experiment n k) (u f : BooleanFunction n) : contrast E u f ≤ 1 :=
  (sub_le_self _ (valid _ _).1).trans (valid ..).2

theorem contrast_flip (E : Experiment n k) (u f : BooleanFunction n) :
    contrast E u (combine u f) = -contrast E u f := by
  have he : combine u (combine u f) = f := by funext;simp [combine]
  rw [contrast,contrast,he,neg_sub]

end Coherent.Free

end QGCT.Masking
