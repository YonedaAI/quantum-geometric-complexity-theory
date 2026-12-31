module

public import QGCT.Control.Trim

/-!
# Lower limits on the first record imposed by the unary clock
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

open QGCT.Torsion

namespace QGCT.Control

structure First (s : Bool) (i d j : ℕ) : Prop where
  heard : d ≤ stream s i j
  silent : ∀ a < j, stream s i a < d

def delay (d : ℕ) := 6*d + 3 + (2*d+2)^(d-1)

variable {s : Bool} {i j d : ℕ}

theorem first_iff : (∃ j, First s i d j) ↔ d ∈ band s i := by
  constructor
  · rintro ⟨j,h⟩
    exact ⟨word j, le_antisymm (no_higher h.silent (by omega : j < 2*j+3)) h.heard⟩
  rintro ⟨w,hw⟩
  have he : ∃ j, d ≤ stream s i j := ⟨index w,by rw [stream,word_index,hw]⟩
  exact ⟨Nat.find he,Nat.find_spec he, fun a h => lt_of_not_ge (Nat.find_min he h)⟩

theorem long_address {w : Word} (hd : 0 < d) (h : d ≤ level s i w) :
    delay d ≤ w.length := by
  obtain ⟨_,hu,he,ht⟩ := reality (hd.trans_le h)
  rw [he] at h
  obtain ⟨hc,hf⟩ := (legal_iff _ _ _ _ _).mp hu
  have hx := h.trans hc.2.1
  have hy := h.trans hc.2.2.1
  have hb := (hf (d-1) (by omega)).1
  unfold Ladner.clock at hb
  have hl := (Nat.pow_le_pow_left (show 2*d+2 ≤ 2*(left w).length+2 by omega) (d-1)).trans hb
  have := space ht
  unfold delay
  omega

theorem late (hd : 0 < d) (h : d ≤ stream s i j) :
    2^delay d ≤ j+1 :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (long_address (w := word j) hd h)).trans
    (two_pow_length_word_le j)

theorem quadratic (h : d ≤ stream s i j) : 4*d*d ≤ j := by
  rcases d.eq_zero_or_pos with rfl|hd
  · simp
  have hh := Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 2*d+2 < delay d by unfold delay; omega)
  have hp : d*d ≤ 2^(2*d) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
  have hu := late hd h
  rw [pow_add,show 2^2 = 4 from rfl] at hh
  rw [mul_assoc]
  omega

end QGCT.Control
