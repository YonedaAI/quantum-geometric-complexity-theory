module

public import QGCT.Continuum.Ends

/-!
# Exact uniform closure on the full closed interval
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion QGCT.Control

open QGCT.Ensemble

namespace QGCT.Continuum

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing NormedSpace

variable {X : Board}

theorem classification :
    X ∈ closed ↔ (∀ t, (X t)ᴴ * X t = 1) ∧ X left ∈ finitePart ∧
      (∀ t, (X t).det = (X left).det) ∧ X right = diagEnd (X left).det := by
  rw [← zero_cell]
  refine ⟨fun hx => ⟨fun t => congrArg (fun Y : Board => Y t) (valid hx).1,
    left_end hx,restricted hx⟩,?_⟩
  rintro ⟨hu,hl,hd,hr⟩
  rw [← finiteEnd] at hl
  obtain ⟨G,hG,hg⟩ := Submonoid.mem_map.mp hl
  change G left = X left at hg
  have hv := admissible hG
  have he := restricted hv
  have h' : G right = X right := by rw [he.2,hr,hg]
  have ha (t : Site) : (G t)ᴴ * G t = 1 := congrArg (fun Y : Board => Y t) (valid hv).1
  have hh : Based (star G * X) := by
    constructor
    · intro t
      change Special ((G t)ᴴ * X t)
      refine ⟨combine (by rw [conjTranspose_conjTranspose,other (ha t)]) (hu t),?_⟩
      rw [det_mul,hd,← hg,← he.1 t,← det_mul,ha,det_one]
    constructor
    · change (G left)ᴴ * X left = 1
      rw [← hg,ha]
    change (G right)ᴴ * X right = 1
    rw [← h',ha]
  have hm := closed.mul_mem hv (based_mem hh)
  rwa [← mul_assoc,(valid hv).2,one_mul] at hm

theorem determinants : X ∈ closed → ∀ t, (X t).det ^ 6 = 1 := by
  intro h t
  rw [(restricted h).1]
  exact (phase_bound (by norm_num : |(0:ℝ)| < 1) (left_end h)).2

end QGCT.Continuum
