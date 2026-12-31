module

public import QGCT.Quantum.ScatterBinomial

/-!
# Counting deficient permutations at one cut
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter

variable {U : Type} [Fintype U] [DecidableEq U] {S T X Y : Finset U}

def escape (S : Finset U) (π : Perm U) := S.filter (fun x => π x ∉ S)

def bad (S : Finset U) := univ.filter (fun π : Perm U => 8*(escape S π).card ≤ S.card)

lemma trapped (π : Perm U) (hb : π ∈ bad S) :
    ∃ T ∈ S.powersetCard (S.card - S.card/8), π ∈ inside T S := by
  have he := (mem_filter.mp hb).2
  have h : S.card - S.card/8 ≤ (S \ escape S π).card := by
    have := le_card_sdiff (escape S π) S
    omega
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq h
  refine ⟨T,mem_powersetCard.mpr ⟨ht.trans sdiff_subset,hc⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hs,hn⟩ := mem_sdiff.mp (ht hx)
  by_contra he'
  exact hn (mem_filter.mpr ⟨hs,he'⟩)

lemma inside_bound (T S : Finset U) (ht : T ⊆ S) (hn : 0 < Fintype.card U) :
    ((inside T S).card:ℝ) ≤ Fintype.card (Perm U) * (S.card/(Fintype.card U:ℝ))^T.card := by
  have hs : S.card ≤ Fintype.card U := card_le_univ _
  have hk := card_le_card ht
  have hc : (0:ℝ) < (Fintype.card U).choose T.card := by
    exact_mod_cast Nat.choose_pos (hk.trans hs)
  apply le_of_mul_le_mul_right _ hc
  rw [← Nat.cast_mul,uniform_mul,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ratio hn hs hk) (by positivity)

lemma bad_bound (S : Finset U) (hn : 0 < Fintype.card U) :
    ((bad S).card:ℝ) ≤ Fintype.card (Perm U) *
      ((S.card.choose (S.card/8) : ℝ) * (S.card/(Fintype.card U:ℝ))^(S.card-S.card/8)) := by
  let k := S.card-S.card/8
  let t := S.powersetCard k
  have he : bad S ⊆ t.biUnion (fun T => inside T S) :=
    fun π h => mem_biUnion.mpr (trapped π h)
  calc
    _ ≤ (↑(∑ T ∈ t, (inside T S).card) : ℝ) := by
      exact_mod_cast (card_le_card he).trans card_biUnion_le
    _ = ∑ T ∈ t, ((inside T S).card:ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _ ∈ t, (Fintype.card (Perm U):ℝ)*(S.card/(Fintype.card U:ℝ))^k := by
      refine sum_le_sum fun T hT => ?_
      have ht := mem_powersetCard.mp hT
      exact (inside_bound T S ht.1 hn).trans_eq (by rw [ht.2])
    _ = _ := by
      have hc : t.card = S.card.choose (S.card/8) := (card_powersetCard k S).trans
        (Nat.choose_symm (by omega))
      rw [sum_const,nsmul_eq_mul,hc]
      unfold k
      ring

lemma bad_power (S : Finset U) (hs : 2*S.card ≤ Fintype.card U) (hn : 0 < Fintype.card U) :
    ((bad S).card:ℝ)^16 ≤ (Fintype.card (Perm U):ℝ)^16 *
      (S.card/(Fintype.card U:ℝ))^(4*S.card) := by
  let p := S.card/(Fintype.card U:ℝ)
  have hn' : 0 < (Fintype.card U:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1/2 := by
    rw [show p = _ from rfl,div_le_div_iff₀ hn' (by norm_num),one_mul,mul_comm]
    exact_mod_cast hs
  apply (pow_le_pow_left₀ (by positivity) (bad_bound S hn) 16).trans
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := decay (s:=S.card) (t:=S.card/8) hp hp' (by omega) rfl
  simpa only [← pow_mul,show 2*S.card*2 = 4*S.card by omega] using
    pow_le_pow_left₀ (by positivity) h 2

end QGCT.Quantum.Scatter
