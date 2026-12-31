module

public import QGCT.Submodular.Mass
public import Mathlib.Tactic.Positivity

/-!
# Discrete information from a mass assignment

An integer k means the mass lies in (4/2^k, 8/2^k]. All comparisons
below are exact, including the cardinality of the exceptional set.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace QGCT.Balance.System

variable {P : Type*} [Fintype P] {B : ℝ} (G : System P B) (root : P)

structure Code (L : ℕ) (k : P → ℕ) : Prop where
  base : k root ≤ 3
  few (m : ℕ) : (univ.filter fun s => k s < m).card ≤ 2^m
  down {s t} : t ∈ G.child s → k s ≤ k t + L
  up {s t} : t ∈ G.forward s → k t ≤ k s + L
  square {s t u} : t ∈ G.child s → u ∈ G.child s →
    k s + k (G.merge t u) ≤ k t + k u + 2*L

variable {G root}

private lemma code_compare {u v : ℕ} {x y C D : ℝ} {L : ℕ}
    (hc : 0 < C) (hd : 0 ≤ D)
    (hu : 2^u * x ≤ C) (hv : C ≤ 2^v * y * 2)
    (he : y ≤ D * x) (hl : 2 * D ≤ 2^L) : u ≤ v + L := by
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  apply le_of_mul_le_mul_right _ hc
  rw [pow_add]
  have h1 := mul_le_mul_of_nonneg_left hv (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) u)
  have h2 := mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ (2:ℝ)^u*2^v*2 from by positivity)
  have h3 := mul_le_mul_of_nonneg_left hu
    (show (0:ℝ) ≤ 2^v*(2*D) from by positivity)
  have h4 := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 2^v * C from by positivity)
  linarith only [h1, h2, h3, h4]

theorem code_exists {L : ℕ} (G : System P B) (root : P)
    (hB : 1 ≤ B) (hL : 32*B ≤ (2:ℝ)^L) : ∃ k : P → ℕ, G.Code root L k := by
  obtain ⟨a, ha⟩ := G.mass_exists root hB
  have hi (s : P) : 1 ≤ 8 / a s := by
    rw [le_div_iff₀ (ha.pos s), one_mul]
    exact (single_le_sum (f := a) (fun i _ => (ha.pos i).le) (mem_univ s)).trans ha.total
  choose k hk using fun s => exists_nat_pow_near (hi s) (show (1:ℝ) < 2 from by norm_num)
  have lo (s : P) : 2^k s * a s ≤ 8 := (le_div_iff₀ (ha.pos s)).mp (hk s).1
  have up (s : P) : 8 < 2^k s * a s * 2 := by
    have h := (div_lt_iff₀ (ha.pos s)).mp (hk s).2
    rw [pow_succ] at h
    linarith only [h]
  have cmp (s t : P) (h : a t ≤ 16*B * a s) : k s ≤ k t + L :=
    code_compare (by norm_num) (by linarith) (lo s) (up t).le h (by linarith)
  refine ⟨k, ?_, ?_, fun h => cmp _ _ (ha.down h), fun h => cmp _ _ (ha.up h), ?_⟩
  · apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    have h := mul_le_mul_of_nonneg_left ha.base (show (0:ℝ) ≤ 2^k root from by positivity)
    linarith only [h, lo root]
  · intro m
    let S := univ.filter fun s => k s < m
    have hs (s : P) (h : s ∈ S) : 8 ≤ (2:ℝ)^m * a s := by
      have h1 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show k s + 1 ≤ m from (mem_filter.mp h).2)
      rw [pow_succ] at h1
      linarith only [up s, mul_le_mul_of_nonneg_right h1 (ha.pos s).le]
    have ht := sum_le_sum hs
    rw [sum_const, nsmul_eq_mul, ← mul_sum] at ht
    have hl := (sum_le_univ_sum_of_nonneg (s := S) (f := a) fun i => (ha.pos i).le).trans ha.total
    have hc : (S.card : ℝ) ≤ 2^m := by
      linarith only [ht, mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 2^m from by positivity)]
    exact_mod_cast hc
  · intro s t u ht hu
    let v := G.merge t u
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    have hL' : (16*B)^2 * 4 ≤ (2:ℝ)^(2*L) := by
      rw [Nat.mul_comm, pow_mul]
      linarith only [pow_le_pow_left₀ (show 0 ≤ 32*B from by linarith) hL 2]
    have hu1 : (2:ℝ)^(k s + k v) * (a s * a v) ≤ 64 := by
      rw [pow_add]
      linarith only [mul_le_mul (lo s) (lo v) (by have := ha.pos v; positivity) (by norm_num)]
    have hu2 : 64 ≤ (2:ℝ)^(k t + k u) * (a t * a u) * 4 := by
      rw [pow_add]
      linarith only [mul_le_mul (up t).le (up u).le (by norm_num) (by have := ha.pos t; positivity)]
    have hq : a t * a u ≤ (16*B)^2 * (a s * a v) := ha.square ht hu
    have h1 := mul_le_mul_of_nonneg_left hu2
      (show (0:ℝ) ≤ 2^(k s + k v) from by positivity)
    have h2 := mul_le_mul_of_nonneg_left hq
      (show (0:ℝ) ≤ 2^(k s + k v) * 2^(k t + k u) * 4 from by positivity)
    have h3 := mul_le_mul_of_nonneg_left hu1
      (show (0:ℝ) ≤ 2^(k t + k u) * (16*B)^2 * 4 from by positivity)
    have h4 := mul_le_mul_of_nonneg_left hL'
      (show (0:ℝ) ≤ 2^(k t + k u) * 64 from by positivity)
    rw [pow_add (2:ℝ) (k t + k u)]
    change (2:ℝ)^(k s + k v) ≤ _
    linarith only [h1, h2, h3, h4]

end QGCT.Balance.System
