module

public import QGCT.Ensemble.Bank

/-!
# Each active qubit is a full quotient of the joint group
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

variable {I : Type*} {t : I → ℝ} {i j : I} {f g : I → Spin}

theorem unitary_bank (ht : ∀ i, |t i| < 1) (hf : f ∈ bank t) (i : I) :
    (f i)ᴴ * f i = 1 := (phase_bound (ht i) (single hf i)).1

theorem compact_bank (ht : ∀ i, |t i| < 1) : IsCompact (bank t : Set (I → Spin)) := by
  have hc : IsCompact { g : I → Spin | ∀ i, g i ∈ unitary Spin } :=
    isCompact_pi_infinite (s := fun _ => (unitary Spin : Set Spin))
      (fun _ => Matrix.isCompact_unitary)
  apply hc.of_isClosed_subset (closed_bank t)
  intro g hg i
  exact ⟨unitary_bank ht hg i,other (unitary_bank ht hg i)⟩

theorem onto (ht : ∀ i, |t i| < 1) (i : I) :
    (bank t).map (Pi.evalMonoidHom (fun _ => Spin) i) = reach tick (reflect (t i)) := by
  apply le_antisymm
  · intro A hA
    obtain ⟨g,hg,rfl⟩ := Submonoid.mem_map.mp hA
    exact single hg i
  apply Submonoid.topologicalClosure_minimal
  · apply Submonoid.closure_le.mpr
    rintro A (rfl|ha)
    · exact Submonoid.mem_map.mpr ⟨_,(generators t).1,rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact Submonoid.mem_map.mpr ⟨_,(generators t).2,rfl⟩
  rw [Submonoid.coe_map]
  exact ((compact_bank ht).image (continuous_apply i)).isClosed

def groupOne (t : I → ℝ) : Family I where
  runs := {
    carrier := { g | g ∈ bank t ∧ ∀ i, Special (g i) }
    one_mem' := ⟨(bank t).one_mem,fun _ => identity⟩
    mul_mem' := fun hx hy => ⟨(bank t).mul_mem hx.1 hy.1,fun i => (hx.2 i).mul (hy.2 i)⟩ }
  valid := fun h => h.2
  reverse := fun h => ⟨bank_star h.1,fun i => (h.2 i).adjoint⟩

theorem quotient (ht : ∀ i, |t i| < 1) (hi : t i ≠ 0) :
    Surjects (groupOne t) i := by
  intro A ha
  have hm := controls (ht i) hi _ ha
  rw [← onto ht i] at hm
  obtain ⟨g,hg,rfl⟩ := Submonoid.mem_map.mp hm
  exact ⟨g,⟨hg,fun j => ⟨unitary_bank ht hg j,(common ht hg j i).trans ha.2⟩⟩,rfl⟩

theorem witness_pulse (ht : ∀ i, |t i| < 1) :
    ∃ f ∈ (groupOne t).runs, ∀ i, half (f i) = t i := by
  refine ⟨clock I ^ 3 * mirrors t,⟨(bank t).mul_mem
    ((bank t).pow_mem (generators t).1 _) (generators t).2,?_⟩,?_⟩
  · intro i
    rw [Pi.mul_apply,Pi.pow_apply]
    change Special (tick ^ 3 * reflect (t i))
    refine ⟨combine (repeat_unitary tick_unitary 3) (reflect_unitary (ht i).le),?_⟩
    rw [det_mul,det_reflect (ht i),third]
    simp [det_fin_two]
  intro i
  rw [Pi.mul_apply,Pi.pow_apply]
  change half (tick ^ 3 * reflect (t i)) = t i
  simp [half,three_reading]

end QGCT.Ensemble
