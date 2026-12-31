module

public import QGCT.Ensemble.Interpolate

/-!
# Exact product closure for shared two-gate programs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

open Filter Topology

variable {I : Type*} {t : I → ℝ} {i j : I} {f g : I → Spin}

theorem closed_of_finite {M : Set (I → Spin)} (hc : IsClosed M)
    (h : ∀ K : Finset I, ∃ g ∈ M, ∀ i ∈ K, g i = f i) : f ∈ M := by
  choose g hg he using h
  have hl : Tendsto g atTop (𝓝 f) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with K hK
    exact (he K i (hK (mem_singleton_self i))).symm
  exact hc.mem_of_tendsto hl (Eventually.of_forall hg)

theorem identity_fiber (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i)
    (hu : ∀ i, Special (f i)) (he : ∀ i j, t i = t j → f i = f j)
    (hz : ∀ i, t i = 0 → f i = 1) : f ∈ bank t := by
  apply closed_of_finite (closed_bank t)
  intro K
  obtain ⟨g,hg,hh⟩ := interpolate ht hp hu he hz K
  exact ⟨g,hg.1,hh⟩

theorem translate (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i)
    (hu : ∀ i, (f i)ᴴ * f i = 1) (he : ∀ i j, t i = t j → f i = f j)
    (hg : g ∈ bank t) (hd : ∀ i, (f i).det = (g i).det)
    (hz : ∀ i, t i = 0 → f i = g i) : f ∈ bank t := by
  have hm : star g * f ∈ bank t := by
    apply identity_fiber ht hp
    · intro i
      change Special ((g i)ᴴ * f i)
      have hv := unitary_bank ht hg i
      exact ⟨combine (by rw [conjTranspose_conjTranspose,other hv]) (hu i),
        by rw [det_mul,hd,← det_mul,hv,det_one]⟩
    · intro i j hij
      change (g i)ᴴ * f i = (g j)ᴴ * f j
      rw [together hg hij,he i j hij]
    intro i hi
    change (g i)ᴴ * f i = 1
    rw [hz i hi,unitary_bank ht hg]
  have h : g * (star g * f) = f := by
    funext i
    change g i * ((g i)ᴴ * f i) = f i
    rw [← Matrix.mul_assoc,other (unitary_bank ht hg i),one_mul]
  exact h ▸ (bank t).mul_mem hg hm

theorem joint (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i) :
    f ∈ bank t ↔ (∀ i, f i ∈ reach tick (reflect (t i))) ∧
      (∀ i j, (f i).det = (f j).det) ∧ (∀ i j, t i = t j → f i = f j) := by
  refine ⟨fun hf => ⟨single hf,common ht hf,fun _ _ => together hf⟩,?_⟩
  rintro ⟨ha,hd,he⟩
  rcases isEmpty_or_nonempty I with hI|hI
  · exact (Subsingleton.elim (1:I → Spin) f) ▸ (bank t).one_mem
  obtain ⟨i⟩ := hI
  obtain ⟨j,hj⟩ : ∃ j, ∀ k, t k = 0 → t k = t j := by
    by_cases h : ∃ k, t k = 0
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun k hk => hk.trans hj.symm⟩
    exact ⟨i,fun k hk => (h ⟨k,hk⟩).elim⟩
  have hh := ha j
  rw [← onto ht j] at hh
  obtain ⟨g,hg,hgj⟩ := Submonoid.mem_map.mp hh
  change g j = f j at hgj
  exact translate ht hp (fun k => (phase_bound (ht k) (ha k)).1) he hg
    (fun k => (hd k j).trans (by rw [← hgj,common ht hg j k]))
    (fun k hk => (he k j (hj k hk)).trans (hgj.symm.trans (together hg (hj k hk).symm)))

end QGCT.Ensemble
