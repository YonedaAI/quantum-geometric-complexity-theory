module

public import QGCT.Entropy.Universality

/-!
# Robust obstruction from an information inequality

Any homogeneous linear inequality violated by finite Shannon entropy
obstructs superlinear prices if it holds on all conditioned unions.
An additive error, even on every test, costs only a linear factor.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Finset

namespace QGCT.Entropy

variable {I : Type*} [Fintype I]

def score (c h : Set I → ℝ) := ∑ s, c s * h s

def tolerance (c h : Set I → ℝ) := score c h / (2*(1 + ∑ s, |c s|))

theorem tolerance_pos {c h : Set I → ℝ} (hh : 0 < score c h) :
    0 < tolerance c h := by unfold tolerance; positivity

theorem stable {c h g : Set I → ℝ} (hh : 0 < score c h)
    (hg : ∀ s, |g s - h s| < tolerance c h) :
    score c h / 2 < score c g := by
  let W := ∑ s, |c s|
  have hW : 0 ≤ W := sum_nonneg fun _ _ => abs_nonneg _
  have hδ := tolerance_pos hh
  have hd : W * tolerance c h < score c h / 2 := by
    have he : (1 + W) * tolerance c h = score c h / 2 := by
      change (1 + W) * (score c h / (2*(1+W))) = _
      have : 0 < 1 + W := by positivity
      field_simp
    linarith only [hδ, he]
  have hu : score c h - score c g ≤ W * tolerance c h := by
    unfold W score
    rw [← sum_sub_distrib, sum_mul]
    apply sum_le_sum
    intro s _
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hg s).le (abs_nonneg _)
  linarith only [hu,hd]

variable {n b D : ℕ} {p : SubmodPrice n b}

def costs (p : SubmodPrice n b) (T : Pool n) (A : I → Pool n) (s : Set I) : ℝ :=
  p.gain T (collect A s)

theorem Simulates.witness {c h : Set I → ℝ} (hh : 0 < score c h)
    (H : Simulates p h (tolerance c h) D) :
    ∃ (T : Pool n) (A : I → Pool n), (D : ℝ) * (score c h / 2) < score c (costs p T A) := by
  obtain ⟨T,A,q,hq,ha⟩ := H
  refine ⟨T,A,?_⟩
  have hq' : (D : ℝ) < q := by exact_mod_cast hq
  have hg := stable (g := fun s => costs p T A s / q) hh ha
  have hdiv : score c h / 2 < score c (costs p T A) / q := by
    simpa only [score, Finset.sum_div, mul_div_assoc] using hg
  have hqp : (0 : ℝ) < q := (Nat.cast_nonneg _).trans_lt hq'
  rw [lt_div_iff₀ hqp, mul_comm] at hdiv
  exact (mul_le_mul_of_nonneg_right hq'.le (half_pos hh).le).trans_lt hdiv

variable {Ω : Type*} {β : I → Type*}
    [Fintype Ω] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- The coefficients and the distribution are fixed before the input length,
the price and the allowed additive error are chosen. -/
theorem obstruction (μ : Ω → ℝ) (hm : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (X : (i : I) → Ω → β i) (c : Set I → ℝ) (hh : 0 < score c (profile μ X)) :
    ∃ K : ℕ, ∀ {n b D : ℕ} (p : SubmodPrice n b),
      (∀ (T : Pool n) (A : I → Pool n), score c (costs p T A) ≤ D) →
      ∀ f : BooleanFunction n, p.value {f} ≤ K * (n+1) * (b+D) := by
  obtain ⟨K,hK⟩ := universal μ hm hs X (tolerance_pos hh)
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / (score c (profile μ X) / 2))
  rw [div_lt_iff₀ (half_pos hh)] at hM
  refine ⟨K*(M+1), ?_⟩
  intro n b D p h f
  by_contra! hf
  have hu : K * (n+1) * (b+M*D) < p.value {f} := by
    apply lt_of_le_of_lt _ hf
    calc
      _ ≤ K * (n+1) * ((M+1)*(b+D)) := by
        apply Nat.mul_le_mul_left
        nlinarith only [Nat.zero_le (M*b), Nat.zero_le D]
      _ = _ := by ring
  obtain ⟨T,A,hA⟩ := (hK p f hu).witness hh
  have hD := mul_le_mul_of_nonneg_left hM.le (Nat.cast_nonneg (α := ℝ) D)
  rw [Nat.cast_mul, mul_comm (M : ℝ), mul_assoc] at hA
  rw [mul_one] at hD
  exact (hD.trans_lt hA).not_ge (h T A)

end QGCT.Entropy
