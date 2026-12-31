module

public import QGCT.Torsion.Filter
public import QGCT.Torsion.Dichotomy

/-!
# A level test in dimension two

The scalar is obtained by a linear filter on the correlations.
No equality test on an unknown real number is assumed computable.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

namespace QGCT.Torsion

variable (s : Bool) (i d : ℕ)

def reading := signal (correlation s i) d

theorem read_eq : reading s i d = signal (moment mass (sample s i)) d := by
  have he : correlation s i = moment mass (sample s i) := by
    funext k
    rw [correlation,measured,Complex.ofReal_re]
  rw [reading,he]

theorem read_interval : reading s i d ∈ Set.Icc (0:ℝ) (1/2) := by
  rw [read_eq]
  exact budget (data s i) (fun _ => ⟨_,rfl⟩) normalized d

theorem small_reading : |reading s i d| < 1 := by
  have hh := read_interval s i d
  rw [abs_of_nonneg hh.1]
  exact hh.2.trans_lt (by norm_num)

def gate := R (small_reading s i d)

def image := group U (gate s i d)

theorem conjugate (b : Bool) (j e : ℕ) : IsConj (gate s i d) (gate b j e) := R_class _ _

variable {i d} {A : Set Word}

theorem present (hi : Decides i A) : 0 < reading s i d ↔ d ∈ band s i := by
  rw [read_eq,works (data s i) (fun _ => ⟨_,rfl⟩)]
  constructor
  · rintro ⟨j,k,_,hk,hd⟩
    have he := ordered.injective hk
    have hm : level s i (word j) ∈ band s i := Set.mem_range_self _
    exact hi.initial hm (hd.trans_eq he.symm)
  rintro ⟨w,hw⟩
  exact ⟨index w,d,mass_pos _,by rw [sample,word_index,hw],le_rfl⟩

theorem absent (hi : Decides i A) : reading s i d = 0 ↔ d ∉ band s i := by
  rw [← present s hi,not_lt]
  exact le_antisymm_iff.trans (and_iff_left (read_interval s i d).1)

theorem infinite_iff (hi : Decides i A) :
    Infinite (image s i d) ↔ d ∈ band s i := by
  rw [← not_finite_iff_infinite,image,gate,finite_iff,absent s hi,not_not]

theorem finite_size (hi : Decides i A) :
    Nat.card (image s i d) = 72 ↔ d ∉ band s i :=
  (size_iff (small_reading s i d)).trans (absent s hi)

theorem nonreturning (hi : Decides i A) :
    (¬ Returns (tick * reflect (reading s i d)) ∨
      ¬ Returns (tick ^ 3 * reflect (reading s i d))) ↔ d ∈ band s i := by
  rw [← not_and_or,words_iff (small_reading _ _ _),absent s hi,not_not]

end QGCT.Torsion
