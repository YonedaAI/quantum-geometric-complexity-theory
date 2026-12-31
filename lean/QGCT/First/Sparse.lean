module

public import QGCT.First.Motion

/-!
# Sparse descriptions must reuse each live input transition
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

def Unique (d : Desc) (s : ℕ) :=
  ∃ r, Moves d s r ∧ ∀ e, used d (some s) e → e = r

theorem scarce {d : Desc} (hcost : expense d ≤ 40)
    {a b c : Entry} (ha : used d none a) (hw : a.1.work.length = d.tapes)
    (hb : Moves d 0 b) (hc : Moves d 1 c) :
    d.tapes = 0 ∧ Unique d 0 ∧ Unique d 1 := by
  have hab : a ≠ b := by
    intro he
    have h := ha.2.1
    rw [he,hb.1.2.1] at h
    contradiction
  have hac : a ≠ c := by
    intro he
    have h := ha.2.1
    rw [he,hc.1.2.1] at h
    contradiction
  have hbc : b ≠ c := by
    intro he
    have h := hb.1.2.1
    rw [he,hc.1.2.1] at h
    contradiction
  have wa := blank_fee ha
  have wb := advance_cost hb
  have wc := advance_cost hc
  have no_more {s : ℕ} {e : Entry} (he : used d (some s) e) : e = b ∨ e = c := by
    by_contra! hn
    have hea : e ≠ a := by
      intro hg
      have h := he.2.1
      rw [hg,ha.2.1] at h
      contradiction
    have := pay_four ha.1 hb.1.1 hc.1.1 he.1 hab hac hbc hea hn.1 hn.2
    have := bit_fee he
    omega
  refine ⟨?_,⟨b,hb,fun e he => ?_⟩,⟨c,hc,fun e he => ?_⟩⟩
  · by_contra hn
    have hne : a.1.work ≠ [] := fun h => hn (hw.symm.trans (by rw [h]; rfl))
    have hl : 11 ≤ fee a := by
      simp only [fee,ite_eq_left ha.2.2,keyFee,ha.2.1,ite_eq_right hne]
      omega
    have := pay_three ha.1 hb.1.1 hc.1.1 hab hac hbc
    omega
  · rcases no_more he with h|h
    · exact h
    have hh := he.2.1
    rw [h,hc.1.2.1] at hh
    contradiction
  rcases no_more he with h|h
  · have hh := he.2.1
    rw [h,hb.1.2.1] at hh
    contradiction
  exact h

theorem sparse {i : ℕ} (h : Matches sat 4 i) (hi : i+1 < 2^161) :
    (descAt i).tapes = 0 ∧ Unique (descAt i) 0 ∧ Unique (descAt i) 1 := by
  obtain ⟨a,ha,hw,_,_⟩ := starts ((matched h (by simp : ([] : List Bool).length ≤ 4)).mpr nil_yes)
  obtain ⟨b,hb⟩ := must_move (through_four h false).1 (through_four h false).2
  obtain ⟨c,hc⟩ := must_move (through_four h true).1 (through_four h true).2
  have hh := budget (b:=160) hi
  exact scarce (by omega) ha hw hb hc
end QGCT.First
