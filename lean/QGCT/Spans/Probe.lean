module

public import QGCT.Spans.Detection

/-!
# Accounting for each probe at a single maximizing space
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

def best (p : Model n I) (k : ℕ) (C : Code n) :=
  ∀ D : Code n, ∑ i, balance k (p.row i) D ≤ ∑ i, balance k (p.row i) C

theorem has_best (p : Model n I) (k : ℕ) : ∃ C, best p k C := by
  obtain ⟨C,_,hh⟩ := maximize (fun _ : Code n => True) ⟨groundCode n,trivial⟩
    (fun C => ∑ i, balance k (p.row i) C)
  exact ⟨C,fun D => hh D trivial⟩

theorem remaining (p : Model n I) (hk : ∀ i, (p.row i).points.card ≤ k)
    (hp : 0 < k) (hc : best p k C) :
    sumTarget p / 2 ≤ (∑ i, unpaid (p.row i) C) + 1 := by
  have h₁ (i : I) : unpaid (p.row i) (groundCode n) ≤ balance k (p.row i) (groundCode n) :=
    le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (reward_pos _ _))
  have h₂ (i : I) : balance k (p.row i) C ≤ target (p.row i)/2 + unpaid (p.row i) C :=
    add_le_add (reward_le _ (hk i) hp C) le_rfl
  have hv := ((sum_le_sum (s := univ) fun i _ => h₁ i).trans
    (hc (groundCode n))).trans (sum_le_sum fun i _ => h₂ i)
  rw [sum_add_distrib,← Finset.sum_div] at hv
  have ht := start_cost p
  unfold sumTarget at ht ⊢
  linarith

theorem probe_fee (p : Model n I) (hk : ∀ i, (p.row i).points.card ≤ k)
    (hc : best p k C) (g : BooleanFunction n) :
    ∑ i, reward k (p.row i) * out C (p.row i).points g ≤ p.total univ (base C) g + 16*2^k := by
  have hh := sum_le_sum (s := univ) fun i _ => pay_balance k (p.row i) C g
  rw [sum_add_distrib,sum_add_distrib] at hh
  have hu := sum_le_sum (s := univ) fun i _ => gain_bound (p.row i) C g
  rw [sum_add_distrib] at hu
  have ht : base C ⊆ insert g (base C) := Set.subset_insert _ _
  have hr (i : I) : Room k (p.row i) C := Or.inl
    ((bounded C _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (hk i)))
  have he := translates_cost p hr ((in_base C).trans ht)
    (Set.mem_insert _ _) ((incl C).trans ht)
  unfold Model.total
  linarith only [hc (extend C g),hh,hu,he]

theorem cost_one (p : Model n I) (hk : ∀ i, (p.row i).points.card ≤ k)
    (hc : best p k C) :
    ∑ i, reward k (p.row i) * out C (p.row i).points (unit n) ≤ 1 + 16*2^k := by
  refine (probe_fee p hk hc _).trans (add_le_add ?_ le_rfl)
  rw [Model.total_eq,sub_le_iff_le_add']
  exact (p.fee univ).step _ (.const true) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)

theorem cost_product (p : Model n I) (hk : ∀ i, (p.row i).points.card ≤ k)
    (hc : best p k C) (x y : C.words) :
    ∑ i, reward k (p.row i) * out C (p.row i).points (bitAnd x.val y.val) ≤
      1 + 16*2^k := by
  refine (probe_fee p hk hc _).trans (add_le_add ?_ le_rfl)
  rw [Model.total_eq,sub_le_iff_le_add']
  exact (p.fee univ).step _ .and (fun j => if j.val = 0 then x.val else y.val)
    (fun _ => by split; exact incl C x.property; exact incl C y.property)

end QGCT.Spans
