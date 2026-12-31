module

public import QGCT.First.Wall

/-!
# An unconditional second increase for the original SAT catalog
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.First

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix

theorem conflict {d : Desc} {t : ℕ} (h : d.tapes = 0)
    (h₀ : Unique d 0) (h₁ : Unique d 1)
    (ht₀ : Test d 0 (t+3)) (ht₁ : Test d 1 (t+3)) : False := by
  obtain ⟨a,b,ha,hb⟩ := loops h h₀ h₁ ht₀ ht₁
  have hy := (begin_iff _ h _ _).mp ht₀.1
  have hn := mt (begin_iff _ h _ _).mpr ht₁.2
  rw [proceed ha.1 ha.2.1 ha.2.2 (by rfl : inputSymbol [1,0,1,0] 1 = some 1),
      proceed hb.1 hb.2.1 hb.2.2 (by rfl : inputSymbol [1,0,1,0] 2 = some 0),
      proceed ha.1 ha.2.1 ha.2.2 (by rfl : inputSymbol [1,0,1,0] 3 = some 1)] at hy
  rw [proceed ha.1 ha.2.1 ha.2.2 (by rfl : inputSymbol [1,1,0,0] 1 = some 1),
      proceed ha.1 ha.2.1 ha.2.2 (by rfl : inputSymbol [1,1,0,0] 2 = some 1),
      proceed hb.1 hb.2.1 hb.2.2 (by rfl : inputSymbol [1,1,0,0] 3 = some 0)] at hn
  have hs := small_output hy
  simp only [List.length_append,List.length_nil] at hs
  have hz : a.2.output.toList = [] := List.length_eq_zero_iff.mp (by omega)
  simp only [hz,List.nil_append,List.append_nil] at hy hn
  have hh (i : ℕ) (hi : 4 ≤ i) :
      inputSymbol [1,0,1,0] i = inputSymbol [1,1,0,0] i := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    simp only [inputSymbol,show 4 + k ≠ 0 by omega,ite_false,
      show 4+k-1 = k+3 by omega,List.drop_succ_cons]
  have he := behind h₀ (by rfl : inputSymbol [1,0,1,0] 4 = some 0) hh t
    (c:=⟨some d.q₀,4,[]⟩) (Or.inl le_rfl) b.2.output.toList
  apply hn
  rw [From,←he]
  exact hy

theorem four_lower : 2^161 ≤ cutoff sat 4 := by
  obtain ⟨i,hi⟩ := at_cutoff sat 4
  by_contra! hn
  obtain ⟨hd,h₀,h₁⟩ := sparse hi (lt_of_le_of_lt i.isLt hn)
  have hp : 1 ≤ i.val := by
    have h := first_gap (restrict sat 4 hi (by decide : 2 ≤ 4))
    have := Ladner.length_word_lt i.val
    omega
  have hc : 3 ≤ Ladner.clock i.val 4 :=
    le_trans (by decide : 3 ≤ (2*4+2)^1) (Nat.pow_le_pow_right (by decide) hp)
  have h0 : Test (descAt i.val) 0 (Ladner.clock i.val 4) := through_four hi false
  have h1 : Test (descAt i.val) 1 (Ladner.clock i.val 4) := through_four hi true
  obtain ⟨n,he⟩ : ∃ n, Ladner.clock i.val 4 = n+3 := ⟨_,(Nat.sub_add_cancel hc).symm⟩
  rw [he] at h0 h1
  exact conflict hd h₀ h₁ h0 h1

theorem second_increase : cutoff sat 2 < cutoff sat 4 := through_two.trans_le four_lower
end QGCT.First
