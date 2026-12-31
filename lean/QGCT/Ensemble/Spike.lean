module

public import QGCT.Ensemble.Launch

/-!
# A single-site operation with a uniform neighborhood of stability
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing

variable {I : Type*} {t : I → ℝ} {i j : I} {f g : I → Spin}
variable {r a b : ℝ}
variable {A B : Spin}

def spike (t : I → ℝ) (i : I) (A : Spin) (j : I) := if t j = t i then A else 1

theorem spike_special (t : I → ℝ) (i : I) (ha : Special A) (j : I) :
    Special (spike t i A j) := by unfold spike; split <;> first | exact ha | exact identity

theorem spike_mem (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i) (hi : t i ≠ 0)
    (ha : Special A) : spike t i A ∈ bank t := by
  apply identity_fiber ht hp (spike_special t i ha)
  · intro j k he
    simp only [spike,he]
  intro j hj
  simp [spike,hj,Ne.symm hi]

theorem Can.mem (hf : Can t r a f) : f ∈ bank t :=
  closure_mono (s := NearWords t r a) (t := (words t : Set (I → Spin))) (fun _ h => h.1) hf

theorem spike_bracket (ht : ∀ i, |t i| < 1) (hf : f ∈ bank t) (B : Spin) :
    pulse f (spike t i B) = spike t i (bracket (f i) B) := by
  funext j
  by_cases h : t j = t i
  · simp [pulse,spike,h,together hf h]
  simp [pulse,spike,h,bracket,other (unitary_bank ht hf j)]

theorem switch_spike (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i) (hi : t i ≠ 0)
    (hf : Can t r a (spike t i A)) (ha : Special A) (hb : Special B)
    (he : half A = half B) : Can t r a (spike t i B) := by
  obtain ⟨X,hx,hX⟩ := same_trace ha hb he
  have h : rotate (spike t i X) (spike t i A) = spike t i B := by
    funext j
    change spike t i X j * spike t i A j * (spike t i X j)ᴴ = _
    by_cases hj : t j = t i <;> simp [spike,hj,hX]
  rw [← h]
  exact hf.rotate ht (spike_mem ht hp hi hx)

theorem convert_spike (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i) (hi : t i ≠ 0)
    (hf : Can t r a f) (ha : Special (f i)) (hn : ¬Central (f i))
    (hb : Special B) (hc : 2*(half (f i))^2-1 ≤ half B) :
    Can t r (2*a) (spike t i B) := by
  obtain ⟨X,hx,he⟩ := attainable ha hn hc (abs_le.mp (bounded hb)).2
  have h := hf.pulse ht (spike_mem ht hp hi hx)
  rw [spike_bracket ht hf.mem] at h
  exact switch_spike ht hp hi h (bracket_special ha hx) hb he

end QGCT.Ensemble
