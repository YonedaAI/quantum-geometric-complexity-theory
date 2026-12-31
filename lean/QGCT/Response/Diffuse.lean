module

public import QGCT.Response.Positive
public import QGCT.Uniform.Thin
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Vanishing in diffuse experiments

A single computable testing apparatus has summable harmonic-weighted
contrast for every faithful measurement of an EXP language. This gives
vanishing response in every family of decreasing probability profiles
whose weight escapes each finite set, even with arbitrary phases.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open QGCT.Uniform QGCT.Uniform.Level Cslib Cslib.Complexity Cslib.Encoding Finset Filter
open scoped Topology Classical

namespace QGCT.Response

def Harmonic (a : ℕ → ℂ) := Summable fun i => ‖a i‖ / ((i:ℝ)+1)

def SparseTests (U : Detector) := Sparse U.pair (fun i => (i+1)*(i+1))

theorem thin : ∃ U : Detector, SparseTests U :=
  sparse_detector (Primrec.nat_mul.comp Primrec.succ Primrec.succ).to_comp

theorem sparse_sum {a : ℕ → ℕ} {D : Set ℕ} (hi : Set.InjOn a D) :
    Summable (fun i => if i ∈ D then majorant (a i) else 0) := by
  apply summable_of_sum_le (c := 2) (fun i => by split <;> simp [majorant_nonneg])
  intro s
  have hj : Set.InjOn a (↑(s.filter (· ∈ D)) : Set ℕ) :=
    hi.mono fun _ hx => (mem_filter.mp hx).2
  have hs := majorant_sum ((s.filter (· ∈ D)).image a)
  rw [sum_image hj] at hs
  rw [← sum_filter]
  exact hs

variable {A : Set Word} {v : Reading} {U : Detector} {a : ℕ → ℂ}

theorem harmonic (h : SparseTests U) (ha : A ∈ EXP encBits) (hv : Faithful A v) :
    Harmonic (contrast v U.pair) := by
  obtain ⟨b,D,hi,hs,h⟩ := h
  have hm : Summable majorant := summable_of_sum_le majorant_nonneg majorant_sum
  apply Summable.of_norm_bounded_eventually_nat ((sparse_sum hi).add hm)
  filter_upwards [h _ ha] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases hd : n ∈ D
  · rw [ite_eq_left hd]
    refine le_add_of_le_of_nonneg ?_ (majorant_nonneg _)
    have hc : ((b n:ℝ)+1)^2 ≤ (n:ℝ) := by
      rw [sq]
      exact_mod_cast hs n hd
    apply le_trans _ (majorant_bound _)
    exact div_le_div₀ (by norm_num) (contrast_le _ _ n) (by positivity)
      (hc.trans (le_add_of_nonneg_right zero_le_one))
  rw [ite_eq_right hd,zero_add]
  have hp : 1/((n:ℝ)+2) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hb := (match_le hv U.preserves (hn hd)).trans
    (pow_le_of_le_one (by positivity) hp (by unfold energy; positivity))
  apply le_trans (div_le_div_of_nonneg_right hb (by positivity))
  unfold majorant
  field_simp
  norm_num

/-- Atomwise decay with a common harmonic envelope permits arbitrary phases. -/
theorem Harmonic.vanish {X : Type*} {l : Filter X} (h : Harmonic a)
    {p : X → ℕ → ℂ} (hp : ∀ n, Tendsto (fun x => p x n) l (𝓝 0))
    (hd : ∀ᶠ x in l, ∀ n, ‖p x n‖ ≤ 1/((n:ℝ)+1)) :
    Tendsto (fun x => ∑' n, a n * p x n) l (𝓝 0) := by
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun x n => a n * p x n) (g := fun _ => (0:ℂ)) h
    (fun n => by simpa using (hp n).const_mul (a n)) (by
      filter_upwards [hd] with x hx
      intro n
      rw [norm_mul,← mul_one_div]
      exact mul_le_mul_of_nonneg_left (hx n) (norm_nonneg _))
  simpa using ht

theorem decreasing_bound {p : ℕ → ℝ} (hp : Antitone p)
    (hs : ∀ s : Finset ℕ, ∑ i ∈ s, p i ≤ 1) (n : ℕ) : p n ≤ 1/((n:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  have ht := sum_le_sum (s := range (n+1)) (f := fun _ => p n) (g := p)
    (fun i hi => hp (Nat.le_of_lt_succ (mem_range.mp hi)))
  simpa using ht.trans (hs _)

theorem Harmonic.diffuse {X : Type*} {l : Filter X} (h : Harmonic a)
    {p : X → ℕ → ℂ} (hp : ∀ n, Tendsto (fun x => p x n) l (𝓝 0))
    (hd : ∀ᶠ x in l, Antitone (fun n => ‖p x n‖) ∧
      ∀ s : Finset ℕ, ∑ i ∈ s, ‖p x i‖ ≤ 1) :
    Tendsto (fun x => ∑' n, a n * p x n) l (𝓝 0) :=
  h.vanish hp (hd.mono fun _ hx => decreasing_bound hx.1 hx.2)

end QGCT.Response
