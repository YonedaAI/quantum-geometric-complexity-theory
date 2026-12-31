module

public import QGCT.Control.Records

/-!
# Removing a comparison level cuts two bits from a witness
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

variable {s : Bool} {i j d k : ℕ} {w : Word}

theorem trim (h : d < level s i w) :
    ∃ v : Word, v.length + 2 ≤ w.length ∧ level s i v = d := by
  obtain ⟨hb,hu,he,ht⟩ := reality ((Nat.zero_le d).trans_lt h)
  rw [he] at h
  obtain ⟨hc,hf⟩ := (legal_iff _ _ _ _ _).mp hu
  have hl := (legal_iff s (left w) (right w) d (time w)).mpr
    ⟨hc.down h.le,fun a ha => hf a (ha.trans h)⟩
  let v := Comparison.encode (left w) (right w) d (time w)
  have h₀ : bit i (false :: v) ≠ bit i (true :: v) := by
    simpa only [bit,done,List.tail_cons,src_false,src_true,v,left_code,right_code,time_code]
      using hb
  exact ⟨v,by unfold v; rw [code_space]; have := space ht; omega,
    by rw [level,ite_eq_right h₀]; simp [v,score,hl]⟩

theorem earlier (h : d < stream s i j) :
    ∃ a, 2*(a+2) ≤ j+1 ∧ stream s i a = d := by
  obtain ⟨v,hv,he⟩ := trim (w := word j) h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hv
  rw [show v.length+2 = v.length+1+1 by omega,pow_succ] at hp
  have ha := hp.trans (two_pow_length_word_le j)
  exact ⟨index v,by have := index_add_two_le v; omega,by rwa [stream,word_index]⟩

theorem no_higher (h : ∀ a < j, stream s i a < d) (hk : k < 2*j+3) :
    stream s i k ≤ d := by
  by_contra! hh
  obtain ⟨a,ha,he⟩ := earlier hh
  exact (h a (by omega)).ne he

end QGCT.Control
