module

public import QGCT.Fourth.Minor
public import QGCT.Transit.Untimed

/-!
# Counting distinct sources with the unary and framed symbol costs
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
open QGCT.Transit (observed)
variable {c : SCfg} {x y o : List ℕ} {b : Option ℕ} {a e : Entry}

open QGCT.Transit (State Source origin pool)

def bonus (s : Source) :=
  (if s = (0,[]) then 8 else 0) +
  (if s = (1,[]) then 4 else 0) +
  (if s = (0,[none]) then 2 else 0)

theorem bonus_total (S : Finset Source) : ∑ s ∈ S, bonus s ≤ 14 := by
  simp only [bonus,sum_add_distrib,Finset.sum_ite_eq']
  split_ifs <;> omega

theorem symbol_price (w : Bits) :
    8 ≤ 2*w.length + bonus ((keyDecoder.decode w).state,(keyDecoder.decode w).work) := by
  by_cases h : 8 ≤ 2*w.length
  · omega
  by_cases e : (keyDecoder.decode w).work = []
  · have hs : (keyDecoder.decode w).state = (undelimit w).length := rfl
    have := length_undelimit_add_dropDelimited_le w
    have hl : (keyDecoder.decode w).state = 0 ∨ (keyDecoder.decode w).state = 1 := by omega
    rw [e]
    rcases hl with he|he <;> rw [he] <;> norm_num [bonus]; omega
  have hq := (cheap _ e).2 (by omega)
  have hr := (cheap _ e).1
  have hw : (keyDecoder.decode w).work.length ≤ 1 := by
    let u := dropDelimited (dropDelimited w)
    have hu : 0 < u.length := by
      apply List.length_pos_iff.mpr
      intro he
      change (frames u).map symDecoder.decode ≠ [] at e
      simp [he] at e
    have hh : 0 < (dropDelimited (dropDelimited w)).length := hu
    have h₁ := rest_cost _ hh
    have h₂ := rest_cost w (by omega)
    change ((frames u).map symDecoder.decode).length ≤ 1
    rw [List.length_map]
    apply (parts u).trans
    unfold u
    omega
  obtain ⟨h₀,he⟩ := hq
  have hl := List.length_pos_iff.mpr e
  rw [show (keyDecoder.decode w).work.length = 1 by omega] at he
  rw [he,h₀]
  norm_num [bonus]
  omega

theorem row_price (w : Bits) : 8 ≤ w.length + bonus (origin (row w)) := by
  have h := symbol_price (undelimit w)
  exact h.trans (Nat.add_le_add_right ((Nat.le_add_right _ _).trans
    (length_undelimit_add_dropDelimited_le w)) _)

theorem source_list (l : List Bits) :
    let S := (l.map (origin ∘ row)).toFinset
    8*S.card ≤ (l.map List.length).sum + ∑ s ∈ S, bonus s := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons,List.toFinset_cons,List.sum_cons,Function.comp_apply]
    dsimp only at ih
    by_cases h : origin (row w) ∈ (l.map (origin ∘ row)).toFinset
    · rw [insert_eq_of_mem h]
      omega
    rw [card_insert_of_notMem h,sum_insert h]
    have := row_price w
    omega

theorem pool_size (w : Bits) :
    let d := decodeDesc (undelimit w)
    34*(pool d).card ≤ w.length+58 := by
  let v := dropDelimited (dropDelimited (undelimit w))
  have hp : pool (decodeDesc (undelimit w)) = ((frames v).map (origin ∘ row)).toFinset := by
    change ((frames v).map row).toFinset.image origin = _
    rw [← List.toFinset_map,List.map_map]
  have hs := source_list (frames v)
  dsimp only at hs ⊢
  rw [hp]
  have hh := bonus_total ((frames v).map (origin ∘ row)).toFinset
  have hl := lengths v
  have hu := List.toFinset_card_le ((frames v).map (origin ∘ row))
  rw [List.length_map] at hu
  have hv : v.length ≤ (undelimit w).length :=
    (Turing.MultiTapeTM.length_dropDelimited_le _).trans (Turing.MultiTapeTM.length_dropDelimited_le _)
  have := length_undelimit_add_dropDelimited_le w
  omega
end QGCT.Fourth
