module

public import QGCT.Gap.LocalGame

/-!
# Reconstructing a locally available wire by majority

The finite game supplies a list of 256·(d+1)²·(n+1) votes chosen from
the existing pool. The linear-size shared majority construction then
gives a uniform extra gate bound for each reconstructed operand.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open QGCT.Moments QGCT.Voting

variable {n d : ℕ} {S T : Pool n} {f : BooleanFunction n}

def voteCount (n d : ℕ) := Game.samples (4*(d+1)) n
def voteCost (n d : ℕ) := 9*(voteCount n d - 1)+1

theorem votes_eq (n d : ℕ) : voteCount n d = 256*(d+1)^2*(n+1) := by
  rw [voteCount,Game.samples]
  ring

theorem majority_columns {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    {R : I → J → Prop} [(i : I) → DecidablePred (R i)] (hi : Fintype.card I ≤ 2^n) (hc : 2*Fintype.card J ≤ 2^d)
    (h : ∀ x : Fin d → I, ∃ j, ∀ i, R (x i) j) :
    ∃ v : Fin (voteCount n d) → J, ∀ i : I,
      2 * (univ.filter fun t => ¬R i (v t)).card < voteCount n d := by
  have hb : 0 < 4*(d+1) := by omega
  have ha (i : I) (j : J) : |loss R i j| ≤ 1 := by
    unfold loss
    split <;> norm_num
  obtain ⟨v,hv⟩ := Game.uniform ha (Game.rate_pos hb) (Game.rate_le hb)
    (game_response hc h) hi (Game.rate_samples hb n)
  refine ⟨v,fun i => ?_⟩
  have he : -margin d + 2 * Game.rate (4*(d+1)) ≤ 0 := by
    unfold margin Game.rate
    push_cast
    field_simp
    linarith
  have hl : ∑ t, loss R i (v t) < 0 :=
    (hv i).trans_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) he)
  have hx : ∑ t, loss R i (v t) =
      2 * ((univ.filter (fun t => ¬R i (v t))).card : ℝ) - voteCount n d := by
    have hu (t) : loss R i (v t) = 2 * (if ¬R i (v t) then 1 else 0) - 1 := by
      by_cases hh : R i (v t) <;> norm_num [loss,hh]
    rw [show voteCount n d = Game.samples (4*(d+1)) n by rfl]
    simp only [hu,sum_sub_distrib,← mul_sum,sum_boole,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one]
  rw [hx] at hl
  exact_mod_cast sub_neg.mp hl

theorem recover_votes (h : f ∈ hull d S) (hs : 2*S.toFinset.card ≤ 2^d) :
    ∃ v : Fin (voteCount n d) → BooleanFunction n, (∀ j, v j ∈ S) ∧ majority v = f := by
  let R := fun (x : BitString n) (g : ↥S.toFinset) => g.val x = f x
  have hh (x : Fin d → BitString n) : ∃ g : ↥S.toFinset, ∀ i, R (x i) g := by
    obtain ⟨g,hg,he⟩ := mem_hull.mp h x
    exact ⟨⟨g,Set.mem_toFinset.mpr hg⟩,fun i => congrFun he i⟩
  have hi : Fintype.card (BitString n) ≤ 2^n := by simp [BitString]
  have hc : 2*Fintype.card ↥S.toFinset ≤ 2^d := by simpa using hs
  obtain ⟨v,hv⟩ := majority_columns hi hc hh
  refine ⟨fun j => (v j).val,fun j => Set.mem_toFinset.mp (v j).property,?_⟩
  funext x
  exact majority_correct _ _ _ (hv x)

theorem recover_synthesis (h : f ∈ hull d S) (hs : 2*S.toFinset.card ≤ 2^d) :
    Synthesis interpretation S {f} (voteCost n d) := by
  obtain ⟨v,hv,rfl⟩ := recover_votes h hs
  exact majority_synthesis v hv

theorem recover_insert (h : f ∈ hull d S) (hs : 2*S.toFinset.card ≤ 2^d) (ht : S ⊆ T) :
    poolCost (insert f T) ≤ poolCost T + voteCost n d := by
  obtain ⟨v,hv,rfl⟩ := recover_votes h hs
  exact majority_insert v fun j => ht (hv j)

end QGCT.Gap.Slices
