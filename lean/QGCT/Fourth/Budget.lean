module

public import QGCT.Fourth.Encoding
public import QGCT.Fourth.Frames

/-!
# A net budget of 61 for the productive keys and mandatory input moves
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Fourth

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First
open QGCT.Transit (Edit Forbidden marks bans prevents limited)
variable {d : Desc} {r : Entry} {i n t : ℕ}

def toll (d : Desc) := ∑ r ∈ d.table.toFinset, base r

theorem aggregate (w : Bits) (ht : 0 < (decodeDesc (undelimit w)).tapes)
    (hr : 4 ≤ (decodeDesc (undelimit w)).table.length) :
    4*(∑ r ∈ (decodeDesc (undelimit w)).table.toFinset, chargeRow r) + 14 ≤ w.length := by
  let y := dropDelimited (dropDelimited (undelimit w))
  have hh : (decodeDesc (undelimit w)).table = (frames y).map row := rfl
  have hs := list_sum chargeRow (decodeDesc (undelimit w)).table
  rw [hh,List.map_map] at hs
  have he : ((frames y).map (chargeRow ∘ row)).sum ≤ ((frames y).map List.length).sum :=
    List.sum_le_sum fun z _ => item z
  rw [hh]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (hs.trans he)) _).trans (headers w ht hr)

theorem occurs {x : List ℕ} (ha : Accepts d x t) : ∃ r ∈ d.table, r.2.output = some 1 := by
  by_contra! hn
  have h (c : SCfg) : (step d x c).2 ≠ some 1 := by
    unfold Universal.step
    split
    · simp
    split
    · simp
    next r h => exact hn _ (List.mem_of_find?_eq_some h)
  have hh (k : ℕ) : 1 ∉ ((stepOut d x)^[k] (init d,[])).2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [stepOut,List.mem_append,Option.mem_toList]
      exact fun he => h _ (he.resolve_left ih)
  have he : ((stepOut d x)^[t] (init d,[])).2 = [1] := congrArg Prod.fst ha
  exact hh t (by rw [he];simp)

theorem heavy {x : List ℕ} (ha : Accepts d x t) (hd : ¬limited d) :
    toll d + 34 ≤ ∑ r ∈ d.table.toFinset, chargeRow r := by
  obtain ⟨r,hr,he⟩ := occurs ha
  have h1 : 2 ≤ ∑ r ∈ d.table.toFinset, extra r.2 := by
    have h := Finset.single_le_sum (f:=fun r : Entry => extra r.2) (fun _ _ => Nat.zero_le _)
      (List.mem_toFinset.mpr hr)
    rwa [extra,ite_eq_left he] at h
  have h₂ := all_ops hd
  simp only [chargeRow,toll,additions,sum_add_distrib,← Finset.mul_sum]
  omega

set_option exponentiation.threshold 500 in
theorem ceiling (hi : i+1 < 2^(396+1)) (hd : ¬limited (descAt i))
    (hr : 4 ≤ (descAt i).table.length) (h : Matches sat 4 i) :
    toll (descAt i) ≤ 61 := by
  have hw : (Ladner.word i).length ≤ 396 := by
    by_contra! hn
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans (Ladner.two_pow_length_word_le i))
  have ht : 0 < (descAt i).tapes := Nat.pos_of_ne_zero fun he => hd (.inl he)
  have h₁ : 4*(∑ r ∈ (descAt i).table.toFinset, chargeRow r) + 14 ≤ (Ladner.word i).length :=
    aggregate _ ht hr
  have h₂ := heavy ((matched h (by simp : ([] : List Bool).length ≤ 4)).mpr nil_yes) hd
  omega
end QGCT.Fourth
