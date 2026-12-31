module

public import QGCT.Relay.Controls

/-!
# Counting classical labels on polynomially many copies
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Relay

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Quantum
open QGCT.Deletion
variable {n : ℕ}

open ComputableInPolyTime

def mismatch (f : Word → Bool) (x : Word) (j : ℕ) :=
  f (tag x j) != f (tag (blank x.length) 0)

def population (q : ℕ) (a : ℕ → Bool) (b : Bool) :=
  (range (2*q+1)).filter fun i => a i = b

theorem total (q : ℕ) (a : ℕ → Bool) :
    (population q a true).card + (population q a false).card = 2*q+1 := by
  simpa only [population,Bool.not_eq_true,card_range] using
    card_filter_add_card_filter_not (s:=range (2*q+1)) (fun i => a i = true)

theorem popular (q : ℕ) (a : ℕ → Bool) :
    ∃ b : Bool, q < (population q a b).card := by
  have := total q a
  by_contra! h
  have := h true
  have := h false
  omega

def probe (k : ℕ → ℕ) (f : Word → Bool) (x : Word) :=
  let q := k x.length
  decide (q < (List.range (2*q+1)).countP (mismatch f x))

theorem probe_iff (k : ℕ → ℕ) (f : Word → Bool) (x : Word) :
    probe k f x = true ↔ k x.length < (population (k x.length) (mismatch f x) true).card := by
  let q := k x.length
  have he : ((List.range (2*q+1)).filter (mismatch f x)).toFinset =
      population q (mismatch f x) true := by
    ext
    simp [population]
  change decide (q < _) = true ↔ q < (population q _ true).card
  rw [decide_eq_true_eq,List.countP_eq_length_filter,←he,List.toFinset_card_of_nodup
    (List.nodup_range.filter _)]

theorem probe_time {k : ℕ → ℕ} (hk : ComputableInPolyTime k encUnary encUnary)
    {f : Word → Bool} (hf : ComputableInPolyTime f encBits encBool) :
    ComputableInPolyTime (probe k f) encBits encBool := by
  have hg : ComputableInPolyTime (fun p : Word × ℕ => mismatch f p.1 p.2)
      (encProd encBits encUnary) encBool :=
    (hf.comp tag_time).bne ((hf.comp blank_time).comp (fst _ _))
  have hn : ComputableInPolyTime (fun x : Word => k x.length) encBits encUnary :=
    hk.comp (by fun_prop)
  have hs : ComputableInPolyTime (fun x : Word => 2*k x.length+1) encBits encUnary := by
    fun_prop
  have hc : ComputableInPolyTime
      (fun x : Word => (List.range (2*k x.length+1)).countP (mismatch f x)) encBits encUnary :=
    countPWith hg id' (ComputableInPolyTime.range.comp hs)
  exact unary_lt' hn hc
end QGCT.Relay
