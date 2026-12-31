module

public import QGCT.Gap.HamiltonPrice
public import QGCT.Gap.CutDyadic

/-!
# A dyadic coverage price for directed Hamiltonicity

The construction uses only a finite sum of unit-valued coverage
tests. Both constants and negations have zero marginal cost.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Hamilton

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics

variable {m : ℕ} {U A : Finset (Fin m)} {u v w i j : Fin m}
  {σ : Equiv.Perm (Fin m)} {x : BitString (m*m)} {z : BitString m}

open QGCT.Gap.Slices.Cut.Cover

theorem first_earn (hh : 2 ≤ U.card) : Earn (graph U) 0 2 := by
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hh
  obtain ⟨x,hx⟩ := uses_arc hj hi hne.symm
  let a := arc i j
  let b := arc j i
  let ρ := pin a (x a)
  have he : a ≠ b := fun ha => hne (arc_eq.mp ha).1
  have hv : Uses (graph U ∘ ρ) b := by
    have hu (y : BitString (m*m)) (hy : y a = x a) : ρ y = y := by
      unfold ρ pin
      rw [← hy,Function.update_eq_self]
    exact ⟨x,by rw [Function.comp_apply,hu _ (Function.update_of_ne he _ _),
      Function.comp_apply,hu _ rfl]; exact hx⟩
  have hp : Pinned ρ a := constant (a := x a) (funext fun _ => by simp [ρ,pin])
  have hd : 1 ≤ (paid ρ {graph U}).card := card_pos.mpr
    ⟨_,charge hp (Set.mem_singleton _) (uses_arc hi hj hne)
      (live_of_surjective rfl (surjective_of_uses hv))⟩
  exact (Earn.zero (graph U ∘ ρ) 0).restrict (pin_simple _ _) rfl (surjective_of_uses hv) hd

def pivots (m : ℕ) := (m-2).choose 2

def twice (m : ℕ) := 2*(m*(m-1)-1)+pivots m

theorem pivots_step (hm : 3 ≤ m) :
    pivots m = pivots (m-1)+(m-3) := by
  unfold pivots
  rw [show m-1-2=m-3 by omega,show m-2=m-3+1 by omega,Nat.choose_succ_succ,
    Nat.choose_one_right,add_comm]

theorem twice_step (hm : 3 ≤ m) :
    twice m = twice (m-1)+2*(m+1)+3*(m-3) := by
  have he : twice m = chargeCount m 2 := by
    simp only [twice,chargeCount,pivots,show (2+1)/2 = 1 by decide,Nat.mul_one]
  have ht : twice (m-1) = chargeCount (m-1) 2 := by
    simp only [twice,chargeCount,pivots,show (2+1)/2 = 1 by decide,Nat.mul_one]
  rw [he,ht,charge_step hm]
  omega

theorem active_earn (hh : 2 ≤ U.card) : Earn (graph U) (pivots U.card) (twice U.card) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases Nat.eq_or_lt_of_le hh with he|ht
    · rw [← he]
      exact first_earn hh
    obtain ⟨u,v,w,p⟩ := plan_exists ht
    have hs : 2 ≤ (U.erase v).card := by rw [card_erase_of_mem p.hv]; omega
    have hc := ih _ (erase_ssubset p.hv) hs
    have hb (z : BitString m) := hc.restrict (inflate_simple u v)
      (contraction p.hu p.hv p.huv hs (fun hv => (mem_heads.mp hv).2.1 rfl) z)
      (graph_surjective hs) (row_bill p ht z)
    have hg := Earn.block (expose p) hb (fun _ => false)
    rw [row_empty,heads_card p,card_erase_of_mem p.hv,← pivots_step ht,← twice_step ht] at hg
    exact hg

theorem coverage (hm : 2 ≤ m) : Earn (directedHamiltonian m) (pivots m) (twice m) := by
  have h : 2 ≤ (univ : Finset (Fin m)).card := by simpa using hm
  simpa only [graph_univ,card_univ,Fintype.card_fin] using active_earn h

theorem twice_eq (hm : 2 ≤ m) : (twice m:ℝ) = 2*floorPrice m := by
  rw [twice,pivots,floor_eq hm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem integral (hm : 2 ≤ m) :
    ∃ p : SubmodPrice (m*m) (2^pivots m), SumOf p.value ∧
      (5*(m:ℝ)^2-9*m+2)/4 ≤ (p.value {directedHamiltonian m}:ℝ)/2^pivots m := by
  obtain ⟨p,hp⟩ := coverage hm
  refine ⟨p.price,p.cover,?_⟩
  change floorPrice m ≤ (p.value {directedHamiltonian m}:ℝ)/2^pivots m
  have he : (2:ℝ)^pivots m * (twice m:ℝ) ≤ 2*p.value {directedHamiltonian m} :=
    by exact_mod_cast hp
  rw [twice_eq hm] at he
  rw [le_div_iff₀ (by positivity)]
  linarith only [he]

end QGCT.Gap.Slices.Cut.Hamilton
