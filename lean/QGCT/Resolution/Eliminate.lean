module

public import QGCT.Resolution.Reject

/-!
# Removing all simulated directions without spending precision
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor

open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Spectral QGCT.Interferometer QGCT.Tomography

namespace QGCT.Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem Close.shorten {A : Experiment E} {B : Experiment F} {x : E} {y : F} {N M : ℕ} {ε : ℝ}
    (h : Close A B x y ε N) (hm : M ≤ N) : Close A B x y ε M :=
  fun w hw => h w (hw.trans hm)

variable [FiniteDimensional ℂ E]
variable {B : Experiment E} {a : Word → Circle} {v : Word} {ε : ℝ} {K : ℕ}

theorem eliminate (hK : 0 < K) (hn : ¬ Hits B K (a v)) (W : Submodule ℂ E)
    (hw : ∀ y ∈ W, motion B y ∈ W) {y : E} (hy : y ∈ W) {x : Hilbert}
    (h : Close (device a) B x y ε (16*K*finrank ℂ W)) :
    ‖coord v x‖^2 ≤ ε := by
  induction W using WellFounded.induction
      (measure (fun W : Submodule ℂ E => finrank ℂ W)).wf generalizing x y with
  | h W ih =>
    by_cases ht : W = ⊥
    · have he := h.energy
      have hz : y = 0 := by simpa [ht] using hy
      have hl : ‖coord v x‖ ≤ ‖x‖ :=
        lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) x (false::v)
      exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans (by simpa [hz] using he)
    obtain ⟨u,hu,t,hunit,he⟩ := direction (motion B) W hw ht
    have hu' : u ≠ 0 := by intro hz; simp [hz] at hunit
    have hd : 4 ≤ (K:ℝ) * ‖(t:ℂ)-a v‖ := le_of_not_gt fun hh =>
      hn ⟨t,⟨u,hu',he⟩,hh⟩
    obtain ⟨m,hm,hr⟩ := opposite_arc _ _ hK hd
    obtain ⟨c,hc,hp⟩ := trinomial _ hr
    have hlt := Submodule.finrank_lt_finrank_of_lt (rest_lt hu hunit)
    have hrm : notch B (a v) m c y ∈ rest W u :=
      rest_iff.mpr ⟨notch_mem _ _ B W hw hy,reject _ _ _ _ he hp y⟩
    have hb : 16*K*finrank ℂ (rest W u) + 8*m ≤ 16*K*finrank ℂ W := by
      have hx := Nat.mul_le_mul_left (16*K) (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hx
      omega
    have hh := (h.shorten hb).notch (a v) m hc
    have hl := ih (rest W u) hlt (restricts _ hw he) hrm hh
    rwa [notch_pass _ _ _ _ hc] at hl

theorem short_hit {y : E} {j : ℕ} (hK : 0 < K) (hj : ε < mass j)
    (h : Close (device a) B (input ()) y ε (16*K*finrank ℂ E)) :
    Hits B K (a (word j)) := by
  by_contra hn
  have hh := eliminate hK hn ⊤ (fun _ _ => trivial) (show y ∈ (⊤ : Submodule ℂ E) from trivial)
    (x := input ()) (by rwa [finrank_top])
  change ‖input () (false::word j)‖^2 ≤ ε at hh
  rw [Interferometer.first,scale,index_word,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (mass_pos _).le] at hh
  exact hj.not_ge hh

end QGCT.Resolution
