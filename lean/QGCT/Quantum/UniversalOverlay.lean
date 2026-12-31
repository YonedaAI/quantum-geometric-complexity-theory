module

public import QGCT.Quantum.UniversalMiss

/-!
# O(n) edges meeting every pair of dense sets
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open scoped Classical

variable {n m k s d : ℕ}

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def Hits (d : ℕ) (p : Fin (trials d (Fintype.card X)) → X × X) :=
  ∀ A B : Finset X, Fintype.card X ≤ d*A.card → Fintype.card X ≤ d*B.card →
    ∃ i, (p i).1 ∈ A ∧ (p i).2 ∈ B

private lemma rate_total (hn : 0 < n) :
    (2:ℝ)^n * 2^n * ((1:ℝ)/2)^(3*n) < 1 := by
  rw [pow_mul,← mul_pow,← mul_pow]
  exact pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'

theorem overlay (hd : 0 < d) (hn : 0 < Fintype.card X) :
    ∃ p : Fin (trials d (Fintype.card X)) → X × X, Hits d p := by
  let n := Fintype.card X
  let W := Fin (trials d n)
  let C := Fintype.card (W → X × X)
  let S := univ.filter fun r : Finset X × Finset X => n ≤ d*r.1.card ∧ n ≤ d*r.2.card
  let F (r : Finset X × Finset X) := maps (univ : Finset W) (r.1 ×ˢ r.2)ᶜ
  have hxy : 0 < Fintype.card (X × X) := by rw [Fintype.card_prod]; positivity
  have h (r) (hr : r ∈ S) : ((F r).card : ℝ) ≤ (1/2:ℝ)^(3*n)*C := by
    obtain ⟨ha,hb⟩ := (mem_filter.mp hr).2
    have ht := maps_bound (univ : Finset W) (r.1 ×ˢ r.2)ᶜ hxy
    rw [card_univ,show Fintype.card W = trials d n from Fintype.card_fin _] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (miss_rate hd hn r.1 r.2 ha hb) (by positivity))
  have hh : S.card ≤ 2^n*2^n := by
    simpa [Fintype.card_prod,n] using card_le_univ S
  have hp : 0 < (C:ℝ) := by unfold C;rw [Fintype.card_fun,Nat.cast_pow];positivity
  have hc : (S.biUnion F).card < C := by
    have ht : (S.card:ℝ) ≤ 2^n*2^n := by exact_mod_cast hh
    have h₁ := (union_bound S F _ h).trans (mul_le_mul_of_nonneg_right ht (by positivity))
    rw [← mul_assoc] at h₁
    exact_mod_cast h₁.trans_lt (by simpa using mul_lt_mul_of_pos_right (rate_total hn) hp :
      2^n*2^n*((1:ℝ)/2)^(3*n)*C < C)
  obtain ⟨p,_,hnp⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.biUnion F).card < (univ : Finset (W → X × X)).card from
      by rw [card_univ]; exact hc)
  refine ⟨p,?_⟩
  intro A B ha hb
  by_contra hno
  apply hnp
  refine mem_biUnion.mpr ⟨(A,B),mem_filter.mpr ⟨mem_univ _,ha,hb⟩,maps_iff.mpr ?_⟩
  intro i _
  exact mem_compl.mpr (fun he => hno ⟨i,mem_product.mp he⟩)


end QGCT.Quantum.Universal
