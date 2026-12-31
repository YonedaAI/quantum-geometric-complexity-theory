module

public import QGCT.Torsion.Certificate
public import QGCT.Torsion.Unified

/-!
# From finite measurements to a free-product certificate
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

open QGCT.Langlands.Arithmetic QGCT.Frobenius

def stream (s : Bool) (i j : ℕ) := level s i (word j)

variable (s : Bool) (i M d : ℕ)

theorem prefix_reading :
    (amplitude (stream s i) M d : ℝ) = signal (moment (cut M) (sample s i)) d / 6 := by
  have h := read ((data s i).truncate M) d
  have he : (∑ j ∈ range M, mass j * multiplier d (sample s i j)) =
      2 * signal (moment (cut M) (sample s i)) d := by
    rw [← h.tsum_eq,tsum_eq_sum (s := range M)]
    · exact sum_congr rfl fun j hj => by rw [cut,ite_eq_left (mem_range.mp hj)]
    intro j hj
    rw [cut,ite_eq_right (mt mem_range.mpr hj),zero_mul]
  rw [cast_amplitude]
  change (∑ j ∈ range M, mass j * multiplier d (sample s i j)) / 12 = _
  rw [he]
  ring

theorem error :
    reading s i d / 6 - (amplitude (stream s i) M d : ℝ) ∈
      Set.Icc (0 : ℝ) ((1/2 : ℝ)^M / 12) := by
  let f (j : ℕ) := mass j * multiplier d (sample s i j)
  have hf (j) : 0 ≤ f j := mul_nonneg (mass_pos _).le (bounds _ _).1
  have hg (j) : f j ≤ mass j := mul_le_of_le_one_right (mass_pos _).le (bounds _ _).2
  have hs : HasSum f (2*reading s i d) := by rw [read_eq]; exact read (data s i) _
  have ht := ((hasSum_nat_add_iff' M).mpr hs)
  have hn := ht.nonneg (fun i => hf _)
  have hu := hasSum_le (fun i => hg (i+M)) ht (Spectral.tail M)
  rw [cast_amplitude]
  change reading s i d / 6 - (∑ j ∈ range M, f j) / 12 ∈ _
  constructor <;> linarith

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem from_character :
    (amplitude (stream s i) M d : ℝ) = signal (line s i M d k p) d / 6 := by
  rw [prefix_reading,signal,signal,initial (m := line s i M d k p)
    (n := moment (cut M) (sample s i)) (fun j hj => line_eq s i M d k p (by omega))]

theorem marker_six : marker (stream s i) M d ^ 6 = 1 := R_six (inside _ _ _)

def parameterAt := parameter k p 6 (marker (stream s i) M d) (marker_six s i M d)

theorem frob_at :
    parameterAt s i M d k p (frob k p 6) = marker (stream s i) M d :=
  parameter_frob k p 6 (marker (stream s i) M d) (marker_six s i M d)

def FreeAt := copy (clock k p (frob k p 6)) (parameterAt s i M d k p (frob k p 6))

theorem free_at :
    FreeAt s i M d k p ↔ ∃ j < M, d ≤ stream s i j := by
  rw [FreeAt,frob_at,clock,parameter_frob,product_certificate,Meets]

variable {i d} {A : Set Word}

theorem witness (hi : Decides i A) :
    (∃ N, FreeAt s i N d k p) ↔ d ∈ band s i := by
  simp only [free_at]
  constructor
  · rintro ⟨N,j,_,hj⟩
    exact hi.initial (Set.mem_range_self _) hj
  rintro ⟨w,hw⟩
  exact ⟨index w+1,index w,Nat.lt_succ_self _,by rw [stream,word_index,hw]⟩

theorem stable_free (hi : Decides i A) :
    (∀ᶠ N in atTop, FreeAt s i N d k p) ↔ d ∈ band s i := by
  constructor
  · exact fun h => (witness s k p hi).mp h.exists
  intro h
  obtain ⟨N,hN⟩ := (witness s k p hi).mpr h
  obtain ⟨j,hj,he⟩ := (free_at _ _ _ _ _ _).mp hN
  filter_upwards [eventually_ge_atTop N] with M hM
  exact (free_at _ _ _ _ _ _).mpr ⟨j,hj.trans_le hM,he⟩

end QGCT.Torsion
