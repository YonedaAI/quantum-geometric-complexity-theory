module

public import QGCT.Gap.FourBlocks

/-!
# The local four-clique stability inequality

For a minimum-degree vertex with k neighbors let m be the number of
edges meeting its closed neighborhood. The slack in the greedy bound
is 9(k+1)+2m−16k. At most four times this many edges need to be deleted
from the m affected edges. The two exceptional cases are an isolated
K₄, where nothing is deleted, and an isolated K₅, where four edges
are deleted.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {i : Fin n}

/-- Saturation of the incidence count forces a whole clique. -/
theorem closed_complete (h : Supported G V) (hi : i ∈ V)
    (hm : ∀ j ∈ V, degree G i ≤ degree G j)
    (he : (neighbors G i).card * ((neighbors G i).card+1) = 2 * (near G (closed G i)).card) :
    near G (closed G i) = complete (closed G i) := by
  let W := closed G i
  let H := near G W
  have hw : W.card = (neighbors G i).card + 1 := closed_card G i
  have hu (j) (hj : j ∈ W) : (neighbors G i).card ≤ degree H j := by
    rw [show H = near G W from rfl,near_degree _ hj]
    exact (neighbors_le G i).trans (hm j (h.closed hi hj))
  have hb := sum_le_sum hu
  rw [sum_const,smul_eq_mul,hw,Nat.mul_comm,he] at hb
  change 2 * H.card ≤ ∑ j ∈ W, degree H j at hb
  apply eq_of_subset_of_card_le
  · intro D hd
    apply mem_complete.mpr
    intro j hj
    by_contra hn
    have hj' : 0 < degree H j := card_pos.mpr ⟨D,mem_filter.mpr ⟨hd,hj⟩⟩
    have hl := sum_le_sum_of_subset (f := degree H) (subset_univ (insert j W))
    rw [sum_insert hn,degree_sum] at hl
    change degree H j + (∑ x ∈ W, degree H x) ≤ 2 * H.card at hl
    omega
  rw [complete_card,closed_card,Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm,he]
  omega

theorem local_numerical {k m : ℕ} (he : k*(k+1) ≤ 2*m)
    (h₃ : ¬(k = 3 ∧ m = 6)) (h₄ : ¬(k = 4 ∧ m = 10)) :
    m + 64*k ≤ 4*(9*(k+1)+2*m) := by
  by_cases hk : 5 ≤ k
  · have hp := Nat.mul_le_mul_left (k-2) hk
    have he' : 5 * (k-2) ≤ k*(k-2) := by simpa [Nat.mul_comm] using hp
    have ht : k*(k-2) = k*k-k*2 := Nat.mul_sub _ _ _
    have hl := Nat.mul_le_mul_left k (show 2 ≤ k by omega)
    rw [Nat.mul_add,Nat.mul_one] at he
    omega
  have hh : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl <;> omega

theorem keep_clique (h : Supported G V) (hi : i ∈ V)
    (hm : ∀ j ∈ V, degree G i ≤ degree G j)
    (he : (neighbors G i).card * ((neighbors G i).card+1) = 2 * (near G (closed G i)).card)
    (hk : 4 ≤ (closed G i).card) :
    ∃ L : Graph n, L ⊆ near G (closed G i) ∧ L.card = 6 ∧
      ∀ H ⊆ away G (closed G i), FourBlocks H → FourBlocks (L ∪ H) := by
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hk
  refine ⟨complete U,?_,?_,fun H hs hh => ?_⟩
  · rw [closed_complete h hi hm he]
    exact complete_mono hu
  · rw [complete_card,hc]
    rfl
  · exact FourBlocks.add U H hc (fun D hd =>
      Disjoint.mono_right hu (mem_filter.mp (hs hd)).2) hh

theorem local_keep (h : Supported G V) (hi : i ∈ V)
    (hm : ∀ j ∈ V, degree G i ≤ degree G j) :
    ∃ L : Graph n, L ⊆ near G (closed G i) ∧
      (∀ H ⊆ away G (closed G i), FourBlocks H → FourBlocks (L ∪ H)) ∧
      (near G (closed G i)).card + 64*(neighbors G i).card ≤
        L.card + 4 * (9*(closed G i).card + 2*(near G (closed G i)).card) := by
  have hw := closed_card G i
  by_cases hx : ((neighbors G i).card = 3 ∧ (near G (closed G i)).card = 6) ∨
      ((neighbors G i).card = 4 ∧ (near G (closed G i)).card = 10)
  · have he : (neighbors G i).card * ((neighbors G i).card+1) =
        2 * (near G (closed G i)).card := by
      rcases hx with ⟨hk,hm⟩ | ⟨hk,hm⟩ <;> rw [hk,hm]
    obtain ⟨L,hs,hc,hl⟩ := keep_clique h hi hm he (by omega)
    exact ⟨L,hs,hl,by omega⟩
  refine ⟨∅,empty_subset _,fun H _ hh => by simpa using hh,?_⟩
  rw [card_empty,zero_add,hw]
  exact local_numerical (closed_edges h hi hm) (fun h => hx (.inl h)) (fun h => hx (.inr h))

end QGCT.Gap.Cover
