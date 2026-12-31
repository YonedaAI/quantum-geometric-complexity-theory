module

public import QGCT.Chirality.RoundTrip

/-!
# A finite record certifies the exact dimension and bond price
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor QGCT.Resolution

open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Spectral QGCT.Interferometer QGCT.Tomography

namespace QGCT.Chirality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open QGCT.Frobenius

def recordBits (s : Bool) (i n K : ℕ) : Fin (K+1) → ℤ × ℤ :=
  fun j => digital (label s i) n j.val

def Consistent (n D : ℕ) {K : ℕ} (data : Fin (K+1) → ℤ × ℤ) :=
  ∃ (B : Experiment (Register D)) (y : Register D), ∀ j : Fin (K+1),
    ‖readPair (ticks n) (data j) - momentAt B y j.val‖ ≤ 31/40 * mass (2*n)

variable {s : Bool} {i n D K : ℕ}

theorem consistent_of_exact {B : Experiment (Register D)} {y : Register D}
    (h : Samples (device (label s i)) B (input ()) y K (tol n)) :
    Consistent n D (recordBits s i n K) := by
  refine ⟨B,y,fun j => ?_⟩
  let z := label s i
  have hh := h j.val (Nat.le_of_lt_succ j.isLt)
  have he := deviation z n j.val
  rw [norm_sub_rev] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ (momentAt (device z) (input ()) j.val) _).trans
    ((add_le_add he hh).trans (by unfold tol; linarith [mass_pos (2*n)]))

theorem enough_samples (h : Consistent n D (recordBits s i n K)) (hk : period (D/2) ≤ K) :
    ¬ Torsion.Meets (Torsion.stream s i) (2*n+1) (D/2) := by
  obtain ⟨B,y,h⟩ := h
  have hp := mass_pos (2*n)
  apply sample_needs (ε := (31/40 + 3/128) * mass (2*n)) (by linarith) (by positivity)
  refine ⟨B,y,fun j hj => ?_⟩
  let a : Fin (K+1) := ⟨j,by omega⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (sensor (label s i) n j) _).trans
    ((add_le_add (deviation _ _ _) (h a)).trans (by linarith))

theorem short (hk : 2*K < D) : Consistent n D (recordBits s i n K) := by
  have hh := cap (device (label s i)) input (2*K)
  obtain ⟨B,y,he⟩ := hh.widen (show Fintype.card Unit * (2*K+1) ≤ D by simpa using hk)
  apply consistent_of_exact (B := B) (y := y ())
  intro j hj
  change ‖Tomography.table (device (label s i)) input () () (turn j) -
    Tomography.table B y () () (turn j)‖ ≤ _
  rw [he () () _ (by rw [Resolution.length]; omega),sub_self,norm_zero]
  exact (tol_pos _).le

theorem digital_iff (hk : period (D/2) ≤ K) :
    Consistent n D (recordBits s i n K) ↔ 2*Blocks.highest (Torsion.stream s i) (2*n+1) ≤ D := by
  rw [← memory,fits_iff]
  refine ⟨fun h => enough_samples h hk,fun h => ?_⟩
  obtain ⟨B,x,_,hx⟩ := uniform_fit (le_refl (tol n)) h
  exact consistent_of_exact (B := B) (y := x) (fun j _ => hx _ (turn j) le_rfl)

theorem digital_price (s : Bool) (i n D : ℕ) (k : Type*) [Field k] [Fintype k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    (¬ Consistent n D (recordBits s i n (period (D/2)))) ↔
      Detects (board s i (2*n+1) (D/2) k p) := by
  rw [digital_iff le_rfl,← memory,fits_iff,not_not,exact_board]

end QGCT.Chirality
