module

public import QGCT.Gap.MaskSlices
public import QGCT.Submodular.Scale

/-!
# Simultaneously costly completions of partial Boolean tables

One submodular price and one ordinary circuit threshold
work for arbitrary labels on almost half the rows. Count
all completions and remove both exceptional sets.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Xor

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open BooleanSemantics

variable {f : Wire n} {U : Pool n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def fill (T : Finset (BitString n)) (h : Wire n) (v : {x // x ∉ T} → Bool) : Wire n :=
  fun x => if he : x ∈ T then h x else v ⟨x,he⟩

theorem fill_card (T : Finset (BitString n)) (h : Wire n) :
    (Set.range (fill T h)).ncard = 2^(2^n-T.card) := by
  have hi : Function.Injective (fill T h) := by
    intro v w hv
    funext x
    simpa [fill,x.property] using congrFun hv x.val
  rw [Set.ncard_range_of_injective hi,Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_subtype_compl (fun x => x ∈ T)]
  simp [BitString]

theorem enough {t : ℕ} (ht : t+2 ≤ 2^n) :
    2^(2^n) + (n+1 + 2^(2^(n+1)/2)) < 2^(2^(n+1) - t) := by
  have h₁ : n < 2^n := Nat.lt_two_pow_self
  have h₂ : 2^n < 2^(2^n) := Nat.lt_two_pow_self
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2^n + 2 ≤ 2^(n+1) - t by rw [pow_succ]; omega)
  rw [pow_add 2 (2^n) 2] at h₃
  rw [show 2^(n+1)/2 = 2^n by rw [pow_succ]; omega]
  omega

def threshold (n : ℕ) := 2^n / (4*n)

theorem threshold_pos (hn : 9 ≤ n) : 1 ≤ threshold n := by
  rw [threshold,Nat.le_div_iff_mul_le (by omega)]
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

structure Costly (n : ℕ) (g : Wire (n+1)) : Prop where
  active : ¬ Static g
  size : threshold n < poolCost {g}
  price : (Balance.width (n+1):ℝ) ≤ 4 * maximumPrice {g}

theorem complete (hn : 9 ≤ n) (T : Finset (BitString (n+1))) (ht : T.card+2 ≤ 2^n)
    (h : Wire (n+1)) : ∃ g, Costly n g ∧ ∀ x ∈ T, g x = h x := by
  obtain ⟨p,hp⟩ := Balance.near_sqrt (show 10 ≤ n+1 by omega)
  let S := univ.filter fun f => 4*p.value {f} < Balance.width (n+1)*Balance.budget (n+1)
  let D := Cslib.Circuits.Boolean.computableFunctions (n+1) (threshold n)
  have hd : D.ncard < 2^(2^n) := card_small_dags_lt (by omega)
  have hm : (D ∪ (S : Set (Wire (n+1)))).ncard < (Set.range (fill T h)).ncard := by
    rw [fill_card]
    apply (Set.ncard_union_le _ _).trans_lt
    rw [Set.ncard_coe_finset]
    exact (Nat.add_le_add hd.le hp).trans_lt (enough ht)
  obtain ⟨g,⟨v,hv⟩,hx⟩ := Set.not_subset.mp (fun hu => hm.not_ge (Set.ncard_mono hu))
  have hs : threshold n < poolCost {g} := by
    rw [Slices.Lift.cost_single]
    apply lt_of_not_ge
    intro hc
    obtain ⟨c,hc',he⟩ := exists_computes_size_eq_complexity (I:=interpretation)
      (f:=Cslib.Circuits.single g)
    exact hx (Or.inl (Cslib.Circuits.Boolean.mem_computableFunctions.mpr
      ⟨c,hc',he.trans_le hc⟩))
  refine ⟨g,⟨?_,hs,?_⟩,?_⟩
  · rintro ⟨c,rfl⟩
    have hl : poolCost {(fun _ : BitString (n+1) => c)} ≤ 1 := by
      rw [Slices.Lift.cost_single]
      exact (Synthesis.const c).complexity_le
    have := threshold_pos hn
    omega
  · have hh : Balance.width (n+1) * Balance.budget (n+1) ≤ 4*p.value {g} :=
      le_of_not_gt (fun he => hx (Or.inr (mem_filter.mpr ⟨mem_univ _,he⟩)))
    have hb := Balance.budget_pos (n+1)
    apply le_trans _ (mul_le_mul_of_nonneg_left (price_le_maximum p hb {g}) (by norm_num))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast hh
  intro x ht
  rw [← hv]
  exact dite_eq_left ht

end QGCT.Gap.PairTests.Isolation.Xor
