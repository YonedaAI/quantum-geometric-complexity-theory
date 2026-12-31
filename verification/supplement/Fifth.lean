module

public import QGCT.Supplement.Joint
public import QGCT.Supplement.Cost
public import QGCT.Supplement.Single
public import QGCT.Supplement.Tight

/-!
# A fifth strict threshold in the SAT comparison table

The five columns use the original clocked-program enumeration and
the paper's binary SAT encoding. No advice or program restriction
appears in the rank theorem. A uniformly growing sequence of
thresholds would still need a separate argument.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 550
open scoped Classical BigOperators
open Filter Finset

namespace QGCT.Later

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First QGCT.Fourth
open QGCT.Transit (limited)
variable {i n m : ℕ}

theorem divide_five (hi : i+1 < 2^493) (h : Matches sat 5 i) :
    limited (descAt i) := by
  by_contra hd
  have h₀ := restrict sat 5 h (by decide : 4 ≤ 5)
  rcases Longer.split_initial hi hd h₀ with ho | ⟨a,e,z,ha,he,hne,hz,ht,hs,hr⟩
  · exact Longer.single h hi hd ho (Longer.crossed h₀ false)
  by_cases hh : ∃ u v, takes (descAt i) none u ∧ takes (descAt i) none v ∧ u.1 ≠ v.1
  · have hc := TapePrice.tight h₀ hi hd ha he hne.symm hz.1 hr hh
    exact Longer.Zero.two_blanks (a:=a) (e:=e) (u:=z) h₀ ha ht hs hz.1.2.1 hc
  obtain ⟨u,hu,hw,_,hl⟩ := starts ((matched h₀ (by simp : ([] : List Bool).length ≤ 4)).mpr nil_yes)
  have hsel : Longer.visible (descAt i) none u := by
    refine ⟨⟨hu,hw⟩,?_⟩
    rwa [(locate_spec hl).2]
  have hv : Longer.Zero.singled (descAt i) none u := by
    intro v h'v
    apply Longer.visible.ext h'v hsel
    exact Classical.byContradiction fun hn => hh ⟨v,u,h'v.1,hsel.1,hn⟩
  exact Longer.Zero.one_blank (a:=a) (e:=e) (u:=z) h₀ ha ht hs hz.1.2.1 hv

theorem fails_118 (hi : i+1 < 2^493) : ¬ Matches sat 118 i := by
  intro h
  exact limited_fails hi (divide_five hi (restrict sat 118 h (by decide))) h

theorem error_118 (hi : i+1 < 2^493) :
    ∃ x : List Bool, x.length ≤ 118 ∧
      ¬ (pIndexed (i,x) = true ↔ cnfDecoder.decode x ∈ SAT) := by
  by_contra! hu
  apply fails_118 hi
  intro x hx
  rw [sat_language]
  exact hu x hx

theorem lower_118 : 2^493 ≤ cutoff sat 118 := by
  obtain ⟨i,hi⟩ := at_cutoff sat 118
  exact (le_of_not_gt (fun h => fails_118 (i:=i.val) h hi)).trans i.isLt

theorem five_thresholds :
    cutoff sat 0 < cutoff sat 2 ∧ cutoff sat 2 < cutoff sat 4 ∧
    cutoff sat 4 < 2^397 ∧ 2^397 ≤ cutoff sat 5 ∧
    cutoff sat 5 < 2^493 ∧ 2^493 ≤ cutoff sat 118 :=
  ⟨first_increase,second_increase,through_four,FixedWidth.lower,
    AfterRelease.through_five,lower_118⟩

theorem rank_five (K : Type*) [Field K] (hn : cutoff sat 118 ≤ n) (hm : 118 ≤ m) :
    5 ≤ (grid sat n m K).rank := by
  have h₀ := first_increase
  have h₂ := second_increase
  have h₄ := FixedWidth.increase
  have h₅ := AfterRelease.through_five.trans_le lower_118
  let S := ({cutoff sat 0, cutoff sat 2, cutoff sat 4, cutoff sat 5,
    cutoff sat 118} : Finset ℕ)
  have hs : S ⊆ seen sat n m := by
    intro a ha
    simp only [S,mem_insert,mem_singleton] at ha
    rw [mem_seen]
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · exact ⟨⟨0,by omega,rfl⟩,by omega⟩
    · exact ⟨⟨2,by omega,rfl⟩,by omega⟩
    · exact ⟨⟨4,by omega,rfl⟩,by omega⟩
    · exact ⟨⟨5,by omega,rfl⟩,by omega⟩
    exact ⟨⟨118,hm,rfl⟩,hn⟩
  have hc : S.card = 5 := by
    simp [S,h₀.ne,h₂.ne,h₄.ne,h₅.ne,(h₀.trans h₂).ne,(h₂.trans h₄).ne,
      (h₄.trans h₅).ne,(h₀.trans (h₂.trans h₄)).ne,(h₂.trans (h₄.trans h₅)).ne,
      (h₀.trans (h₂.trans (h₄.trans h₅))).ne]
  rw [grid_rank,←hc]
  exact card_le_card hs

theorem eventually_five (K : Type*) [Field K] :
    ∀ᶠ n : ℕ in atTop, 5 ≤ (grid sat n n K).rank := by
  filter_upwards [eventually_ge_atTop (cutoff sat 118),eventually_ge_atTop 118] with n hn hm
  exact rank_five K hn hm

end QGCT.Later
