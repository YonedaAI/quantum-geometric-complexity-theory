module

public import QGCT.Ensemble.Extension

/-!
# Tracking a uniform bound while interpolating finitely many outputs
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

def NearWords (t : I → ℝ) (r a : ℝ) :=
  {f ∈ words t | ∀ i, |t i| < r → ‖f i - 1‖ ≤ a}

def Can (t : I → ℝ) (r a : ℝ) (f : I → Spin) := f ∈ closure (NearWords t r a)

theorem both {P Q S : Set (I → Spin)} {m : (I → Spin) → (I → Spin) → (I → Spin)}
    (hc : Continuous (Function.uncurry m))
    (h : ∀ x ∈ P, ∀ y ∈ Q, m x y ∈ S) (hf : f ∈ closure P) (hg : g ∈ closure Q) :
    m f g ∈ closure S := by
  have hh : (f,g) ∈ closure (P ×ˢ Q) := by rw [closure_prod_eq]; exact ⟨hf,hg⟩
  exact map_mem_closure (f := Function.uncurry m) (x := (f,g)) hc hh (fun z hz => h _ hz.1 _ hz.2)

theorem pulse_word (hf : f ∈ words t) (hg : g ∈ words t) : pulse f g ∈ words t :=
  (words t).mul_mem ((words t).mul_mem ((words t).mul_mem hf hg) (word_star hf)) (word_star hg)

theorem continuous_pulse :
    Continuous (Function.uncurry (pulse (I := I))) :=
  ((continuous_fst.mul continuous_snd).mul continuous_fst.star).mul continuous_snd.star

def rotate (f g : I → Spin) := f*g*star f

theorem Can.rotate (ht : ∀ i, |t i| < 1) (hf : Can t r a f) (hg : g ∈ bank t) :
    Can t r a (Ensemble.rotate g f) := by
  refine both (P := (words t : Set (I → Spin))) (Q := NearWords t r a) (S := NearWords t r a)
    (m := Ensemble.rotate) ((continuous_fst.mul continuous_snd).mul continuous_fst.star)
    ?_ hg hf
  intro x hx y hy
  refine ⟨(words t).mul_mem ((words t).mul_mem hx hy.1) (word_star hx),?_⟩
  intro i hi
  change ‖x i * y i * (x i)ᴴ - 1‖ ≤ a
  rw [preserve (unitary_bank ht (word_mem hx) i)]
  exact hy.2 i hi

theorem Can.pulse (ht : ∀ i, |t i| < 1) (hf : Can t r a f) (hg : g ∈ bank t) :
    Can t r (2*a) (Ensemble.pulse f g) := by
  refine both (P := NearWords t r a) (Q := (words t : Set (I → Spin)))
    (S := NearWords t r (2*a)) continuous_pulse ?_ hf hg
  intro x hx y hy
  refine ⟨pulse_word hx.1 hy,fun i hi =>
    (initial_shrink (unitary_bank ht (word_mem hx.1) i)
      (unitary_bank ht (word_mem hy) i)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hx.2 i hi) (by norm_num)

theorem Can.contract (ht : ∀ i, |t i| < 1) (hf : Can t r a f) (hg : Can t r b g) :
    Can t r (2*a*b) (Ensemble.pulse f g) := by
  refine both (P := NearWords t r a) (Q := NearWords t r b) (S := NearWords t r (2*a*b))
    continuous_pulse ?_ hf hg
  intro x hx y hy
  refine ⟨pulse_word hx.1 hy.1,fun i hi =>
    (Ensemble.contract (unitary_bank ht (word_mem hx.1) i)
      (unitary_bank ht (word_mem hy.1) i)).trans ?_⟩
  have h := hx.2 i hi
  have k := hy.2 i hi
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) k (norm_nonneg _)
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans h))

end QGCT.Ensemble
