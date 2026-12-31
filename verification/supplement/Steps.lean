module

public import QGCT.Supplement.Fifth
public import QGCT.Supplement.Three

/-!
# Exact rank through five input bits
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 550
open scoped Classical BigOperators
open Finset

namespace QGCT.Later

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First QGCT.Fourth
variable {i n : ℕ}

theorem blank_length (h : Matches sat 0 i) : 32 ≤ (Ladner.word i).length := by
  have hb : Accepts (descAt i) [] (Ladner.clock i 0) :=
    (matched h (w:=[]) (by decide)).mpr nil_yes
  obtain ⟨a,ha,ho⟩ := ThirdCut.empty_winner (complete _) hb
  have hp := ThirdCut.pays_blank ha ho
  have hh : ThirdCut.price a ≤ ThirdCut.payment (descAt i) :=
    single_le_sum (f:=ThirdCut.price) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr ha.1.1)
  have ht := ThirdCut.billing (i:=i) (List.ne_nil_of_mem ha.1.1)
  dsimp only at ht
  omega

theorem lower_zero : 2^32 ≤ cutoff sat 0 := by
  obtain ⟨i,h⟩ := at_cutoff sat 0
  exact ((Nat.pow_le_pow_right (by decide) (blank_length h)).trans
    (Ladner.two_pow_length_word_le i.val)).trans i.isLt

theorem plateau : cutoff sat 0 = cutoff sat 1 := by
  refine le_antisymm (cutoff_mono sat (by decide)) ((cutoff_le _ _ _).mpr ?_)
  obtain ⟨i,h⟩ := at_cutoff sat 0
  refine ⟨i,?_⟩
  have hi : i.val+1 < 2^33 := lt_of_le_of_lt i.isLt through_zero
  have hs : (Ladner.word i.val).length ≤ 32 := by
    by_contra! hn
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans (Ladner.two_pow_length_word_le _))
  intro w hw
  match w with
  | [] => exact h _ le_rfl
  | [b] =>
    refine iff_of_false ?_ (one_no b)
    intro hx
    change pIndexed (i.val,[b]) = true at hx
    obtain ⟨r,hr,hl,_⟩ := starts ((matching_bit ..).mp hx)
    have hr' : takes (descAt i.val) (some (eBit b)) r := ⟨hr,hl⟩
    have hp := ThirdCut.bit_price hr'
    have hh : ThirdCut.price r ≤ ThirdCut.payment (descAt i.val) :=
      single_le_sum (f:=ThirdCut.price) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hr.1)
    have ht := ThirdCut.billing (i:=i.val) (List.ne_nil_of_mem hr.1)
    dsimp only at ht
    omega
  | _::_::_ => simp at hw

theorem initial_profile :
    2^32 ≤ cutoff sat 0 ∧ cutoff sat 0 = cutoff sat 1 ∧ cutoff sat 1 < 2^33 ∧
    2^160 ≤ cutoff sat 2 ∧ cutoff sat 2 = cutoff sat 3 ∧ cutoff sat 3 < 2^161 ∧
    2^161 ≤ cutoff sat 4 ∧ cutoff sat 4 < 2^397 ∧
    2^397 ≤ cutoff sat 5 ∧ cutoff sat 5 < 2^493 ∧ 2^493 ≤ cutoff sat 118 :=
  ⟨lower_zero,plateau,plateau ▸ through_zero,ThirdCut.lower,ThirdCut.equal,
    ThirdCut.band.2,four_lower,through_four,FixedWidth.lower,AfterRelease.through_five,lower_118⟩

theorem rank_exact (K : Type*) [Field K] (hn : cutoff sat 5 ≤ n) :
    (grid sat n 5 K).rank = 4 := by
  refine le_antisymm ?_ (FixedWidth.rank_four K hn le_rfl)
  rw [grid_rank]
  let A := ({cutoff sat 0,cutoff sat 2,cutoff sat 4,cutoff sat 5} : Finset ℕ)
  have hs : seen sat n 5 ⊆ A := by
    intro a ha
    obtain ⟨⟨m,hm,rfl⟩,_⟩ := (mem_seen ..).mp ha
    interval_cases m <;> simp [A,←plateau,←ThirdCut.equal]
  have h₀ := first_increase
  have h₂ := second_increase
  have h₄ := FixedWidth.increase
  have hc : A.card = 4 := by
    simp [A,h₀.ne,h₂.ne,h₄.ne,(h₀.trans h₂).ne,(h₂.trans h₄).ne,(h₀.trans (h₂.trans h₄)).ne]
  exact (card_le_card hs).trans hc.le

end QGCT.Later
