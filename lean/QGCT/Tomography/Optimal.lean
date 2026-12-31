module

public import QGCT.Tomography.Cycle

/-!
# Exact single-probe identification length including dimension one
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Tomography

open QGCT.Rotor Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {I : Type*} {A : Experiment E} {x : I → E}

theorem zero_fits (A B : Experiment E) (x : I → E) : Fits (table A x) 0 B x := by
  intro i j w hw
  have h := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
  subst w
  rfl

theorem zero_next : ForcesThrough A x 0 1 ↔ ∀ i, x i = 0 := by
  constructor
  · intro h i
    let P : Experiment E := ⟨fun _ => LinearIsometry.id,fun _ _ => rfl⟩
    let Q : Experiment E := ⟨fun _ => (LinearIsometryEquiv.neg ℂ).toLinearIsometry,
      fun _ _ => neg_neg _⟩
    have hp := h P (zero_fits A P x) i i [false] le_rfl
    have hq := h Q (zero_fits A Q x) i i [false] le_rfl
    have hh : ⟪x i,x i⟫_ℂ = ⟪x i,-x i⟫_ℂ := hp.trans hq.symm
    rw [inner_neg_right] at hh
    have hz : (2:ℂ) * ⟪x i,x i⟫_ℂ = 0 := by rw [two_mul,add_eq_zero_iff_eq_neg]; exact hh
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left two_ne_zero)
  intro h B _ i j w _
  simp [table,h i]

theorem initial : Determines A x 0 ↔ ∀ i, x i = 0 := by
  refine ⟨fun he => zero_next.mp (he.through _),?_⟩
  intro h B _
  funext i j w
  simp [table,h i]

theorem initial_positive [Fintype I] (A : Experiment E) (x : I → E) (i : I) (h : x i ≠ 0) :
    1 ≤ finrank ℂ (ball A x 0) := by
  have h₀ := start_mem A x i 0
  by_contra! he
  have hz : ball A x 0 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [hz,Submodule.mem_bot] at h₀
  exact h h₀

theorem single [FiniteDimensional ℂ E] (A : Experiment E) (x : Unit → E) :
    Determines A x (2 * finrank ℂ E - 1) := by
  by_cases h : x () = 0
  · exact (initial.mpr (fun _ => h)).mono (Nat.zero_le _)
  have hp := initial_positive A x () h
  have hl := (ball A x 0).finrank_le
  exact (horizon A x).mono (by omega)

namespace Necklace

theorem normal (d : ℕ) : ‖seed d ()‖ = 1 := by simp [seed,e]

theorem sharp (d : ℕ) (N : ℕ) :
    Determines (walk d) (seed d) N ↔ 2*d+1 ≤ N := by
  constructor
  · intro h
    by_contra! hn
    have he := h.mono (show N ≤ 2*d by omega)
    cases d with
    | zero =>
      have hz := initial.mp he ()
      have hh := normal 0
      simp [hz] at hh
    | succ k => exact not_yet (k+1) (L := k) (by omega) he
  intro h
  exact (single (walk d) (seed d)).mono (by rw [dimension]; omega)

theorem first_difference (d : ℕ) :
    ∃ B : Experiment (Space d), Fits (table (walk d) (seed d)) (2*d) B (seed d) ∧
      ∃ w : List Bool, w.length = 2*d+1 ∧ table B (seed d) () () w ≠ table (walk d) (seed d) () () w := by
  have hn : ¬Determines (walk d) (seed d) (2*d) := mt (sharp d _).mp (by omega)
  unfold Determines at hn
  push Not at hn
  obtain ⟨B,hB,he⟩ := hn
  refine ⟨B,hB,?_⟩
  by_contra! hh
  apply he
  apply (sharp d (2*d+1)).mpr le_rfl B
  intro i j w hw
  rcases Nat.eq_or_lt_of_le hw with hw|hw
  · exact hh _ hw
  exact hB i j w (by omega)

end Necklace

end QGCT.Tomography
