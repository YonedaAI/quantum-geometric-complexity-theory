module

public import QGCT.Gap.InversionBudget

/-!
# Loss of one or two rank boundaries

At the two kinds of integer average, removing one or two boundaries
makes the price fall strictly. The quantitative bound comes from
applying the batch construction to the smaller descent rank.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n h b m B : ℕ} {r : BitString n → ℕ} {S : Pool n}
  {p : SubmodPrice n b} {E A : Finset ℕ} {d : Finset ℕ → ℕ}

theorem Deficit.pair_bound (hd : Deficit E d) (hp : ∀ A ⊆ E, A.card = 2 → 1 ≤ d A)
    {A : Finset ℕ} (ha : A ⊆ E) : A.card ≤ d A + 1 := by
  by_cases hc : A.card ≤ 1
  · omega
  by_cases hu : A.card = 2
  · have hh := hp A ha hu
    omega
  obtain ⟨X,hx,he,hl⟩ := hd.drop ha (by omega)
  have ih := hd.pair_bound hp (hx.trans ha)
  have hs : d X < d A := by
    by_contra! hh
    have hw := Nat.mul_le_mul_left X.card hh
    rw [← he,Nat.succ_mul] at hl
    omega
  omega
termination_by A.card
decreasing_by omega

theorem plateau_left (ht : excess h = slots h) :
    h = 2*slots h ∧ 2^level h = slots h + 1 := by
  have hl := level_le h
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (h+1)
  rw [pow_succ] at hh
  simp only [excess,level,slots] at ht hl ⊢
  omega

theorem plateau_right (ht : excess h = 0) (hs : 1 < slots h) :
    ∃ k, level h = k+1 ∧ 2^k = slots h ∧ h+1 = 2*slots h := by
  have hl := level_le h
  unfold excess at ht
  cases he : level h with
  | zero =>
    rw [he,pow_zero] at ht
    unfold slots at hs
    omega
  | succ k =>
    rw [he,pow_succ] at ht hl
    refine ⟨k,rfl,?_⟩
    unfold slots at hs ⊢
    omega

theorem below_plateau (hb : 0 < B) (hh : h+1 = 2*B) (he : 2^m = B+1) :
    level h = m ∧ slots h = B ∧ excess h = B-1 := by
  have hl : level h = m := by
    apply (Nat.log_eq_iff (Or.inr ⟨by decide,by omega⟩)).mpr
    rw [pow_succ,he]
    omega
  rw [excess,hl,he,slots]
  omega

theorem squeezed_bound (hp : NotOnly p) (hb : 0 < b)
    (hm : Monotone r) (hr : ∀ x, r x ≤ h) (ha : A ⊆ evenCuts h)
    (hh : A ⊆ range h) :
    let j := h-A.card
    p.value (carry r A) * slots j ≤ (level j * slots j + excess j) * b := by
  let j := h-A.card
  obtain ⟨hfit,hle⟩ := squeezed_rank hm hr A (even_mem ha) hh
  have hc : inversionCost (carry r A) (slots j) ≤ slots j * level j + excess j :=
    rank_batch_upper ((squeezed_mono A).comp hm) hfit hle (Nat.mul_comm (slots j) (excess j)).le
  have hu := inversion_reserve hp hb ((cost_spec (weighted_access notCost n)
    (carry r A) (slots j)).left 0)
  rw [Nat.mul_comm (slots j)] at hu hc
  exact hu.trans (Nat.mul_le_mul_right _ hc)

theorem boundary_loss (hp : NotOnly p) (hb : 0 < b)
    (hm : Monotone r) (hr : ∀ x, r x ≤ h) (ht : RankFits r S)
    (hs : (m+1)*b ≤ p.value S) (ha : A ⊆ evenCuts h) (hh : A ⊆ range h)
    (hu : 0 < B) (he : h-A.card+1 = 2*B) (hk : 2^m = B+1) :
    b ≤ B * lossOfCuts p r A := by
  have hm' : S ⊆ carry r ∅ := by
    intro f hf x y hx hy
    exact ht x y hx (by simpa using hy) f hf
  have hv := squeezed_bound hp hb hm hr ha hh
  obtain ⟨hl,hc,hq⟩ := below_plateau hu he hk
  dsimp only at hv
  rw [hl,hc,hq] at hv
  rw [lossOfCuts,Nat.mul_sub]
  apply Nat.le_sub_of_add_le
  have he' := congrArg (· * b) (show B-1+1 = B by omega)
  rw [Nat.succ_mul] at he'
  linarith only [Nat.mul_le_mul_left B (hs.trans (p.mono hm')),hv,he']

theorem cuts_valid (hh : 0 < h) (ha : A ⊆ evenCuts h) : A ⊆ range h := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (ha hi)
  have hj' := mem_range.mp hj
  unfold slots at hj'
  rw [mem_range]
  omega

end QGCT.Gap.Slices
