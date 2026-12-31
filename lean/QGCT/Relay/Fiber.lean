module

public import QGCT.Relay.Labels

/-!
# A single prediction error forces a mixed label with many orthogonal positive words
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

def Mixed (f : Word → Bool) (m q : ℕ) :=
  ∃ (x y : Word) (S : Finset ℕ), x.length = m ∧ y.length = width m ∧
    x ∈ sat.language ∧ y ∉ sat.language ∧ q < S.card ∧
    ∀ j ∈ S, j < 2*q+1 ∧ f (tag x j) = f y

theorem many {x : Word} {f : Word → Bool} {k : ℕ → ℕ} (hx : 2 ≤ x.length)
    (hh : ¬Right {w | probe k f w = true} x) :
    Mixed f x.length (k x.length) := by
  let q := k x.length
  let y := tag (blank x.length) 0
  obtain ⟨hy,hy'⟩ := tag_at (show 1 ≤ x.length by omega)
  have hp := probe_iff k f x
  change ¬ (probe k f x = true ↔ x ∈ sat.language) at hh
  by_cases ht : x ∈ sat.language
  · have hl : (population q (mismatch f x) true).card ≤ q :=
      le_of_not_gt (fun h => hh (iff_of_true (hp.mpr h) ht))
    have ht' := total q (mismatch f x)
    refine ⟨x,y,_,rfl,hy,ht,hy',show q < (population q (mismatch f x) false).card by
      omega,fun j hj => ?_⟩
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact ⟨mem_range.mp hj,by simpa [mismatch,y] using he⟩
  have hl : q < (population q (mismatch f x) true).card :=
    hp.mp (by by_contra h; exact hh (iff_of_false h ht))
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_le q |>.trans_lt hl)
  have hne : f (tag x i) ≠ f y := by simpa [mismatch,y] using (mem_filter.mp hi).2
  obtain ⟨x',he,ht'⟩ := positive hx
  obtain ⟨b,hb⟩ := popular q (fun j => f (tag x' j))
  have hyb : ∃ z, List.length z = width x.length ∧ z ∉ sat.language ∧ b = f z := by
    by_cases he' : b = f y
    · exact ⟨y,hy,hy',he'⟩
    exact ⟨tag x i,tag_length ..,mt (tag_sat ..).mp ht,by
      cases b <;> cases h : f y <;> cases h' : f (tag x i) <;> simp_all⟩
  obtain ⟨z,hz,hz',hbz⟩ := hyb
  refine ⟨x',z,_,he,hz,ht',hz',hb,fun j hj => ?_⟩
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  exact ⟨mem_range.mp hj,hj'.trans hbz⟩
end QGCT.Relay
