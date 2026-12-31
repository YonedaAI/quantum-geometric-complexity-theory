module

public import QGCT.First.Budget
public import QGCT.First.Pairs

/-!
# First mandatory transitions and the first strict SAT threshold increase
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

def locate (d : Desc) (k : Key) := d.table.find? (fun e => decide (e.1 = k))
def used (d : Desc) (b : Option ℕ) (r : Entry) :=
  r ∈ d.table ∧ r.1.input = b ∧ Live r.2

theorem first_live {d : Desc} {x : List ℕ} {t : ℕ} (h : Accepts d x t) :
    ∃ r, locate d ((init d).key x d.q₀) = some r ∧ Live r.2 := by
  cases t with
  | zero => exact False.elim (by cases h)
  | succ t =>
    suffices hl : (step d x (init d)).1.state ≠ none ∨ (step d x (init d)).2 ≠ none by
      unfold locate
      simp only [Universal.step,show (init d).state = some d.q₀ from rfl] at hl
      split at hl
      · simp at hl
      · next r hr => exact ⟨r,hr,hl⟩
    by_contra! hn
    have he : (stepOut d x)^[t] (stepOut d x (init d,[])) = stepOut d x (init d,[]) := Function.iterate_fixed
      (stepOut_of_state_eq_none (d:=d) (x:=x) hn.1 (stepOut d x (init d,[])).2) t
    rw [Accepts,simulate,Function.iterate_succ_apply,he] at h
    simp [stepOut,hn.2] at h

theorem locate_spec {d : Desc} {k : Key} {r : Entry} (h : locate d k = some r) :
    r ∈ d.table ∧ r.1 = k :=
  ⟨List.mem_of_find?_eq_some h,of_decide_eq_true (List.find?_some (p:=fun e : Entry => decide (e.1 = k)) h)⟩

theorem starts {d : Desc} {x : List ℕ} {t : ℕ} (h : Accepts d x t) :
    ∃ r, used d x.head? r ∧ r.1.work.length = d.tapes ∧ r.1.state = d.q₀ ∧
      locate d ((init d).key x d.q₀) = some r := by
  obtain ⟨r,hr,hl⟩ := first_live h
  obtain ⟨hm,hk⟩ := locate_spec hr
  refine ⟨r,⟨hm,?_,hl⟩,?_,?_,hr⟩ <;> rw [hk]
  · rfl
  · simp [SCfg.key, init]
  rfl

theorem bit_fee {d : Desc} {r : Entry} {b : ℕ} (h : used d (some b) r) :
    11 + 4*b ≤ fee r := by
  simp only [fee,ite_eq_left h.2.2,keyFee,h.2.1]
  omega

theorem blank_fee {d : Desc} {r : Entry} (h : used d none r) : 5 ≤ fee r := by
  rw [fee, ite_eq_left h.2.2]
  omega

theorem first_gap {i : ℕ} (h : Matches sat 2 i) : 80 ≤ (Ladner.word i).length := by
  obtain ⟨a,ha,_,_,_⟩ := starts ((matched h (by decide : ([] : List Bool).length ≤ 2)).mpr nil_yes)
  obtain ⟨b,hb,_,_,_⟩ := starts ((matched h (by decide :
    [true,false].length ≤ 2)).mpr (pair_yes false))
  change used (descAt i) none a at ha
  change used (descAt i) (some 1) b at hb
  have hn : a ≠ b := by
    intro he
    have hs := ha.2.1
    rw [he,hb.2.1] at hs
    contradiction
  have hh := pay_two ha.1 hb.1 hn
  have hc : 4 * expense (descAt i) ≤ (Ladner.word i).length := total_fee _
  have := bit_fee hb
  have := blank_fee ha
  omega

theorem pair_lower : 2^80 ≤ cutoff sat 2 := by
  obtain ⟨i,hi⟩ := at_cutoff sat 2
  have hn : 2^80 ≤ i.val+1 :=
    (Nat.pow_le_pow_right (by decide) (first_gap hi)).trans (Ladner.two_pow_length_word_le _)
  exact hn.trans i.isLt

theorem first_increase : cutoff sat 0 < cutoff sat 2 :=
  through_zero.trans_le (le_trans (by decide) pair_lower)
end QGCT.First
