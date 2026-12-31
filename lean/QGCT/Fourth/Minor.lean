module

public import QGCT.Fourth.Conflict
public import QGCT.Fourth.Agreement

/-!
# A fourth strict threshold in the original SAT table over every field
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

open Filter

set_option exponentiation.threshold 500

theorem divide (hi : i+1 < 2^397) (h : Matches sat 4 i) :
    limited (descAt i) := by
  by_contra hn
  exact failure (forced hi h hn) h

theorem excluded (hi : i+1 < 2^397) :
    Uniform.Search.base i ≠ sat.language := by
  intro he
  exact Transit.fails (divide hi ((fixed_index sat i).mpr he 4)) he

theorem exhaustion : ∃ m, 2^397 ≤ cutoff sat m := by
  by_contra! h
  have hh (m) : Fits sat (2^397-1) m := (cutoff_le ..).mp (by have := h m; omega)
  obtain ⟨i,hi⟩ := (compact sat _).mp hh
  exact excluded (i:=i.val) (by have := i.isLt;omega) hi

theorem increase : ∃ m, 4 < m ∧ cutoff sat 4 < cutoff sat m := by
  obtain ⟨m,hm⟩ := exhaustion
  have hh : cutoff sat 4 < cutoff sat m := through_four.trans_le hm
  exact ⟨m,lt_of_not_ge (fun he => hh.not_ge (cutoff_mono sat he)),hh⟩

theorem rank_four (K : Type*) [Field K] {b m n : ℕ}
    (hb : cutoff sat 4 < cutoff sat b) (hc : cutoff sat b ≤ n) (hm : b ≤ m) :
    4 ≤ (grid sat n m K).rank := by
  have h₀ : cutoff sat 0 < cutoff sat 2 := first_increase
  have h₂ : cutoff sat 2 < cutoff sat 4 := second_increase
  have hl : 4 < b := lt_of_not_ge (fun h => hb.not_ge (cutoff_mono sat h))
  let S : Finset ℕ := {cutoff sat 0,cutoff sat 2,cutoff sat 4,cutoff sat b}
  have hs : S ⊆ seen sat n m := by
    intro a ha
    simp only [S,mem_insert,mem_singleton] at ha
    rw [mem_seen]
    rcases ha with rfl|rfl|rfl|rfl
    · exact ⟨⟨0,by omega,rfl⟩,by omega⟩
    · exact ⟨⟨2,by omega,rfl⟩,by omega⟩
    · exact ⟨⟨4,by omega,rfl⟩,by omega⟩
    exact ⟨⟨b,hm,rfl⟩,hc⟩
  have ht : S.card = 4 := by
    simp [S,h₀.ne,h₂.ne,hb.ne,(h₀.trans h₂).ne,(h₂.trans hb).ne,(h₀.trans (h₂.trans hb)).ne]
  rw [grid_rank,←ht]
  exact card_le_card hs

theorem eventually_four (K : Type*) [Field K] :
    ∀ᶠ n : ℕ in atTop, 4 ≤ (grid sat n n K).rank := by
  obtain ⟨b,_,h⟩ := increase
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (cutoff sat b)] with n hn hc
  exact rank_four K h hc hn
end QGCT.Fourth
