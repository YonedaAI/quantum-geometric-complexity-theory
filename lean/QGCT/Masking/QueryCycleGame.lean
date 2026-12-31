module

public import QGCT.Masking.QueryCycleEnergy

/-!
# Sparse detection or majority recovery for powered sign moments

One labelled list separates the candidate from every reference
member, or each of its XOR rows is a strict majority of reference
XOR rows and their complements. The number of rows in the list
uses the entropy of the original reference family.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting
open scoped Classical

namespace Coherent.Cycles

variable {n c m k B D j : ℕ} {F : Finset (BooleanFunction n)} {x : BooleanFunction n}

theorem contrast (hB : 0 < B) (hk : 0 < k) (hD : 0 < D) (h : D * 2^(n*c) ≤ B^(2*k))
    {u g : BooleanFunction n} {z : Fin m → BitString n}
    (hz : ∀ a, (B:ℝ) * |correlation u z (row g c a) (origin n)| < m) :
    (D:ℝ) * energy c k u z g < (m:ℝ)^(2*k) := by
  have he : ∑ a, (B:ℝ)^(2*k) * (correlation u z (row g c a) (origin n))^(2*k) <
      ∑ _a : Fin c → BitString n, (m:ℝ)^(2*k) := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro a _
    rw [← (even_two_mul k).pow_abs (correlation u z (row g c a) (origin n)),← mul_pow]
    exact pow_lt_pow_left₀ (hz a) (by positivity) (by omega)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,rows,← pow_mul,
    nsmul_eq_mul] at he
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (B:ℝ)^(2*k))
  rw [mul_left_comm]
  apply (mul_lt_mul_of_pos_left he (by positivity : 0 < (D:ℝ))).trans_le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

def length (n c B j : ℕ) := Game.samples B (j+n*c+1)

def WinsFor (F : Finset (BooleanFunction n)) (x : BooleanFunction n) (r c k D m : ℕ) : Prop :=
  ∃ a : Fin r → BitString n, ∃ z : Fin m → BitString n,
    ∀ g ∈ F, (D:ℝ)*energy c k (row x r a) z g < (m:ℝ)^(2*k)

def Wins (F : Finset (BooleanFunction n)) (x : BooleanFunction n) (c k D m : ℕ) : Prop :=
  WinsFor F x c c k D m

theorem Wins.out (h : Wins F x c k D m) (hD : 0 < D) : x ∉ F := by
  intro hx
  obtain ⟨a,z,hz⟩ := h
  exact (hz x hx).not_ge ((energy_self a x z).trans (le_mul_of_one_le_left (energy_nonneg ..)
    (by exact_mod_cast (show 1 ≤ D from hD))))

theorem alternativeFor (r : ℕ) (hf : #F ≤ 2^j) (hB : 0 < B) (hk : 0 < k) (hD : 0 < D)
    (h : D * 2^(n*c) ≤ B^(2*k)) {T : BooleanFunction n → Prop}
    (ht : ∀ f ∈ F, ∀ a, T (row f c a)) (x : BooleanFunction n) :
    (∀ a, ∃ v : Fin (Game.samples B n) → Candidate T,
      majority (fun i => vote (v i)) = row x r a) ∨ WinsFor F x r c k D (length n c B j) := by
  let J := (F × (Fin c → BitString n)) × Bool
  let φ : J → Candidate T := fun e =>
    (⟨row e.1.1.val c e.1.2,ht _ e.1.1.property _⟩,origin n,e.2)
  have hJ : Fintype.card J ≤ 2^(j+n*c+1) := by
    simp only [J,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,pow_succ,pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)
  by_cases he : WinsFor F x r c k D (length n c B j)
  · exact Or.inr he
  left
  intro a
  let u := row x r a
  have hA (y) (e : J) : |score u y (φ e)| ≤ 1 := by simp [score,abs_mul,sign_abs]
  rcases Game.alternative hA hB (rows n).le hJ with ⟨v,hv⟩|⟨z,hz⟩
  · exact ⟨φ ∘ v,correct _ hv⟩
  exfalso
  apply he
  refine ⟨a,z,fun g hg => contrast hB hk hD h ?_⟩
  intro b
  have hh := hz ((⟨g,hg⟩,b),false)
  have ht' := hz ((⟨g,hg⟩,b),true)
  have hp : (B:ℝ)*correlation u z (row g c b) (origin n) < length n c B j := by
    simpa [score,vote,Variant,correlation,φ,length] using hh
  have hn : (B:ℝ)*(-correlation u z (row g c b) (origin n)) < length n c B j := by
    simpa [score,vote,Variant,correlation,φ,length,sign_flip,mul_neg,sum_neg_distrib] using ht'
  change (B:ℝ) * |correlation u z (row g c b) (origin n)| < length n c B j
  rcases le_total 0 (correlation u z (row g c b) (origin n)) with hu|hu
  · rwa [abs_of_nonneg hu]
  rwa [abs_of_nonpos hu]

theorem alternative (hf : #F ≤ 2^j) (hB : 0 < B) (hk : 0 < k) (hD : 0 < D)
    (h : D * 2^(n*c) ≤ B^(2*k)) {T : BooleanFunction n → Prop}
    (ht : ∀ f ∈ F, ∀ a, T (row f c a)) (x : BooleanFunction n) :
    (∀ a, ∃ v : Fin (Game.samples B n) → Candidate T,
      majority (fun i => vote (v i)) = row x c a) ∨ Wins F x c k D (length n c B j) :=
  alternativeFor c hf hB hk hD h ht x

end Coherent.Cycles

end QGCT.Masking
