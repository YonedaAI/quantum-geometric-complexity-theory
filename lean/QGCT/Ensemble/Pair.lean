module

public import QGCT.Ensemble.Family

/-!
# Distinguishing a pair by projective trace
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

theorem flip (hi : Surjects F i) (h : Isolates F j {i}) : Isolates F i {j} := by
  intro A ha
  obtain ⟨f,hf,rfl⟩ := hi A ha
  obtain ⟨g,hg,he,hk⟩ := h _ (F.valid hf j).adjoint
  refine ⟨f*g,F.runs.mul_mem hf hg,?_,?_⟩
  · rw [Pi.mul_apply,hk i (by simp),mul_one]
  rintro k (rfl : k = j)
  rw [Pi.mul_apply,he,other (F.valid hf k).1]

theorem linked (hi : Surjects F i) (hj : Surjects F j) (h : ¬ Isolates F i {j})
    (hf : f ∈ F.runs) : Central (f i) ↔ Central (f j) := by
  constructor
  · exact fun hc => by
      by_contra hn
      exact h (flip hi (isolate hj hf hn (by simpa)))
  intro hc
  by_contra hn
  exact h (isolate hi hf hn (by simpa))

theorem projective_two (hi : Surjects F i) (hj : Surjects F j) (h : ¬ Isolates F i {j})
    (hf : f ∈ F.runs) : half (f i) = 0 ↔ half (f j) = 0 := by
  have he := linked hi hj h (F.runs.pow_mem hf 2)
  simp only [Pi.pow_apply] at he
  rw [← torsion (F.valid hf i),← torsion (F.valid hf j),he,linked hi hj h hf]

theorem half_test (hi : Surjects F i) (hj : Surjects F j) (h : ¬ Isolates F i {j})
    (hf : f ∈ F.runs) : half (f i ^ 2) ≤ 0 ↔ half (f j ^ 2) ≤ 0 := by
  rw [← crossing (F.valid hf i),← crossing (F.valid hf j)]
  constructor
  · rintro ⟨A,ha,he⟩
    obtain ⟨g,hg,rfl⟩ := hi A ha
    exact ⟨_,F.valid hg j,(projective_two hi hj h (pulse_mem hf hg)).mp he⟩
  rintro ⟨A,ha,he⟩
  obtain ⟨g,hg,rfl⟩ := hj A ha
  exact ⟨_,F.valid hg i,(projective_two hi hj h (pulse_mem hf hg)).mpr he⟩

def squared (F : Family I) (i j : I) (A B : Spin) : Prop :=
  ∃ f ∈ F.runs, A = f i ^ 2 ∧ B = f j ^ 2

theorem locked (hi : Surjects F i) (hj : Surjects F j) (h : ¬ Isolates F i {j})
    (hf : f ∈ F.runs) : (half (f i))^2 = (half (f j))^2 := by
  have hs : half (f i ^ 2) = half (f j ^ 2) := by
    apply reconstruct (R := squared F i j) _ _ _ ⟨f,hf,rfl,rfl⟩
    · rintro X Y ⟨g,hg,rfl,rfl⟩
      simp only [sq]
      exact ⟨(F.valid hg i).mul (F.valid hg i),(F.valid hg j).mul (F.valid hg j)⟩
    · rintro X Y ⟨g,hg,rfl,rfl⟩
      exact ⟨g^2,F.runs.pow_mem hg 2,by rw [Pi.pow_apply],by rw [Pi.pow_apply]⟩
    rintro X Y ⟨g,hg,rfl,rfl⟩
    exact half_test hi hj h hg
  rw [square (F.valid hf i),square (F.valid hf j)] at hs
  linarith

theorem separate (hi : Surjects F i) (hj : Surjects F j)
    (hf : f ∈ F.runs) (hd : (half (f i))^2 ≠ (half (f j))^2) :
    Isolates F i {j} := by
  by_contra h
  exact hd (locked hi hj h hf)

end QGCT.Ensemble
