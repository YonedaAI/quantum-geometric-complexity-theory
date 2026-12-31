module

public import QGCT.Fourth.Operations

/-!
# Charging the delimiters even for a truncated last frame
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

theorem lengths (w : Bits) :
    2*((frames w).map List.length).sum + (frames w).length ≤ w.length+1 := by
  fun_induction frames w with
  | case1 => simp
  | case2 w _ ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    by_cases h : dropDelimited w = []
    · rw [h,frames_nil,List.map_nil,List.sum_nil,List.length_nil]
      have := length_undelimit_add_dropDelimited_le w
      omega
    have := head_cost w h
    omega

theorem headers (w : Bits) (ht : 0 < (decodeDesc (undelimit w)).tapes)
    (hr : 4 ≤ (decodeDesc (undelimit w)).table.length) :
    let s := (frames (dropDelimited (dropDelimited (undelimit w)))).map List.length
    4*s.sum + 14 ≤ w.length := by
  let v := undelimit w
  let y := dropDelimited (dropDelimited v)
  change 0 < (undelimit v).length at ht
  change 4 ≤ ((frames y).map row).length at hr
  rw [List.length_map] at hr
  have hp := parts y
  have h₁ := lengths y
  have hy : 0 < (dropDelimited (dropDelimited v)).length := lt_of_lt_of_le (by omega) hp
  have h₂ := rest_cost _ hy
  have h₃ := rest_cost v (by omega)
  have h₄ : 2*v.length ≤ w.length :=
    (Nat.le_add_right _ _).trans (length_undelimit_add_dropDelimited_le w)
  change 4*((frames y).map List.length).sum + 14 ≤ w.length
  unfold y at *
  omega

theorem list_sum (a : Entry → ℕ) (l : List Entry) :
    ∑ r ∈ l.toFinset, a r ≤ (l.map a).sum := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : r ∈ l.toFinset
    · rw [insert_eq_of_mem h]
      omega
    rw [sum_insert (by assumption)]
    omega
end QGCT.Fourth
