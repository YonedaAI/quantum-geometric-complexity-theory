module

public import QGCT.Ensemble.Pair

/-!
# Commutators combine any finite list of protected qubits
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

variable {I : Type*} {F : Family I} {i j : I} {K : Set I}
  {f g : I → Spin} {A B : Spin}

theorem equator : Special (frame 0 1) := frame_special (by simp)

theorem combine_pins {L : Set I} (hi : Surjects F i)
    (hk : Isolates F i K) (hl : Isolates F i L) : Isolates F i (K ∪ L) := by
  have hc : ¬ Central (frame 0 1) := by rw [central_iff equator]; simp
  obtain ⟨A,ha,he⟩ := attainable (c := 0) equator hc (by simp) zero_le_one
  obtain ⟨f,hf,hfi,hfk⟩ := hk _ equator
  obtain ⟨g,hg,hgi,hgl⟩ := hl _ ha
  refine isolate hi (pulse_mem hf hg) ?_ ?_
  · rw [pulse,hfi,hgi,central_iff (bracket_special equator ha),he]
    norm_num
  intro k h
  left
  rcases h with h|h
  · exact quiet_left (Or.inl (hfk k h)) (F.valid hg k)
  exact quiet_right (F.valid hf k) (Or.inl (hgl k h))

theorem finitely (hi : Surjects F i) (hk : K.Finite)
    (h : ∀ j ∈ K, Isolates F i {j}) : Isolates F i K := by
  induction K, hk using Set.Finite.induction_on with
  | empty =>
    intro A ha
    obtain ⟨f,hf,he⟩ := hi A ha
    exact ⟨f,hf,he,by simp⟩
  | @insert j K _ _ ih =>
    rw [← Set.singleton_union]
    exact combine_pins hi (h j (Set.mem_insert _ _))
      (ih fun k h' => h k (Set.mem_insert_of_mem _ h'))

theorem separate_zero (hi : Surjects F i) (hf : f ∈ F.runs)
    (hp : half (f i) ≠ 0) (hu : |half (f i)| < 1) (hz : half (f j) = 0) :
    Isolates F i {j} := by
  refine isolate hi (F.runs.pow_mem hf 2) ?_ ?_
  · rw [Pi.pow_apply]
    intro hh
    apply hp
    exact (torsion (F.valid hf i)).mp ⟨hh,by
      rw [central_iff (F.valid hf i)]
      nlinarith [sq_abs (half (f i)),abs_nonneg (half (f i))]⟩
  rintro k (rfl : k = j)
  rw [Pi.pow_apply]
  exact ((torsion (F.valid hf k)).mpr hz).1

end QGCT.Ensemble
