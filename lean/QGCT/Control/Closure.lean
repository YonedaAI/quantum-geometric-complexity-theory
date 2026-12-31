module

public import QGCT.Control.Switching

/-!
# The exact closure including the scalar phase restriction
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

def sixPhases : Submonoid Spin where
  carrier := {A | Aᴴ * A = 1 ∧ A.det ^ 6 = 1}
  one_mem' := by simp
  mul_mem' := fun h k => ⟨combine h.1 k.1,by rw [det_mul,mul_pow,h.2,k.2,one_mul]⟩

theorem phases_closed : IsClosed (sixPhases : Set Spin) := by
  have hi : Continuous (id : Spin → Spin) := continuous_id
  exact (isClosed_eq (hi.matrix_conjTranspose.mul hi) continuous_const).inter
    (isClosed_eq (hi.matrix_det.pow 6) continuous_const)

variable {t : ℝ}

theorem phase_bound (h : |t| < 1) : reach tick (reflect t) ≤ sixPhases := by
  apply Submonoid.topologicalClosure_minimal _ _ phases_closed
  apply Submonoid.closure_le.mpr
  rintro A (rfl|hA)
  · exact ⟨tick_unitary,by rw [← det_pow,tick_return,det_one]⟩
  obtain rfl := Set.mem_singleton_iff.mp hA
  exact ⟨reflect_unitary h.le,by rw [show 6 = 2*3 from rfl,pow_mul,← det_pow,
    reflect_two h.le,det_one,one_pow]⟩

theorem complete (h : |t| < 1) (hn : t ≠ 0) : reach tick (reflect t) = sixPhases := by
  apply le_antisymm (phase_bound h)
  intro A ha
  obtain ⟨k,_,hk⟩ := primitive.eq_pow_of_pow_eq_one ha.2
  have hd : (tick^k).det = A.det := by
    rw [det_pow,show tick.det = phase by simp [tick,det_fin_two]]
    exact hk
  have hu := repeat_unitary tick_unitary k
  have hs : Special ((tick^k)ᴴ * A) := by
    refine ⟨combine (by rw [conjTranspose_conjTranspose,other hu]) ha.1,?_⟩
    rw [det_mul,← hd,← det_mul,hu,det_one]
  have hm := controls h hn _ hs
  have hl := (reach tick (reflect t)).mul_mem
    ((reach tick (reflect t)).pow_mem (available _ _).1 k) hm
  rwa [← Matrix.mul_assoc,other hu,one_mul] at hl

def finitePart := (group U Torsion.zero).toSubmonoid.map (Units.coeHom Spin)

theorem small_edge : reach tick (reflect 0) ≤ finitePart := by
  have hf : IsClosed (finitePart : Set Spin) := by
    unfold finitePart
    rw [Submonoid.coe_map]
    exact ((Set.finite_coe_iff.mp small.1).image _).isClosed
  apply Submonoid.topologicalClosure_minimal _ _ hf
  apply Submonoid.closure_le.mpr
  rintro A (rfl|hA)
  · exact Submonoid.mem_map.mpr ⟨U,hU,rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp hA
  exact Submonoid.mem_map.mpr ⟨Torsion.zero,hX,rfl⟩

def probe : Spin := frame (↑((3:ℝ)/5)) (↑((4:ℝ)/5))

theorem probe_special : Special probe := by
  apply frame_special
  rw [Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/5),
    Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4/5)]
  norm_num

theorem zero_misses : probe ∉ reach tick (reflect 0) := by
  intro hm
  obtain ⟨A,hA,he⟩ := Submonoid.mem_map.mp (small_edge hm)
  obtain ⟨i,j,b,hb⟩ := known A hA
  change A.val = probe at he
  rw [he] at hb
  cases b
  · have := congrArg (fun M : Spin => M 0 1) hb
    norm_num [shape,probe,frame] at this
  have := congrArg (fun M : Spin => M 0 0) hb
  norm_num [shape,probe,frame] at this

theorem exact_control (h : |t| < 1) :
    Universal (reach tick (reflect t)) ↔ t ≠ 0 :=
  ⟨fun hu he => zero_misses (he ▸ hu _ probe_special),controls h⟩

theorem one_target (h : |t| < 1) :
    probe ∈ reach tick (reflect t) ↔ Universal (reach tick (reflect t)) :=
  ⟨fun hu => controls h (fun he => zero_misses (he ▸ hu)),fun hu => hu _ probe_special⟩

end QGCT.Control
