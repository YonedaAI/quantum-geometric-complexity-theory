module

public import QGCT.Masking.QueryTaggedPrice
public import QGCT.Masking.QueryCylinder

/-!
# A robust gate and price bound at the entropy scale

An edit family with cardinality at least 2^(bm) affords a gate lower bound of bm divided by a linear
function of the width. The same bound controls additional adversarial
edits after translation and complement.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch Noise
open scoped Classical

namespace Coherent.Tagged

variable {n b m t s : ℕ}

def Expensive (f : BooleanFunction n) (s : ℕ) :=
  HardBall f s (Nat.sqrt s) s

def light (n s : ℕ) := {f : BooleanFunction n | ¬ Expensive f s}

def capacity (n s : ℕ) := n+1+(Dense.capacity n s+1)+(n+1)*s

theorem light_count (hs : s ≤ 2^n) : (light n s).ncard ≤ 2^capacity n s := by
  have hd : Fintype.card (BitString n × Bool) ≤ 2^(n+1) := by
    rw [Fintype.card_prod,rows,Fintype.card_bool,pow_succ]
  let v := fun (j : BitString n × Bool) h => Variant h j.1 j.2
  obtain ⟨hc,hp⟩ := Dense.cap hs (Nat.sqrt_le' s)
  apply le_trans _ (buffer_card (r := s) _ v (both_count hc hp) hd)
  apply Set.ncard_mono
  intro f hf
  by_contra hx
  apply hf
  intro x b y hy
  rw [variant_edits] at hy
  have hh : y ∉ {w : BooleanFunction n | Moments.Small s w} ∪ {w | Cheap (Nat.sqrt s) w} := by
    intro hw
    exact hx (Dense.contained _ v (j := (x,b)) hw hy)
  exact ⟨lt_of_not_ge (fun h => hh (Or.inl h)),lt_of_not_ge (fun h => hh (Or.inr h))⟩

def level (n b m : ℕ) := b*m/(4096*(n+3))

theorem light_rare (h : 2^b*m ≤ 2^n) (ht : 2*(t+1+1002*(n+3)) ≤ b*m) :
    2^(t+1)*(light (n+2) (level n b m)).ncard ≤ 2^(b*m) := by
  have hs : level n b m ≤ 2^(n+2) :=
    ((Nat.div_le_self _ _).trans ((Nat.mul_le_mul_right m (Nat.lt_two_pow_self.le)).trans h)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  apply (Nat.mul_le_mul_left _ (light_count hs)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hh : 4096*(n+3)*level n b m ≤ b*m := Nat.mul_div_le _ _
  unfold capacity Dense.capacity
  nlinarith only [ht,hh,Nat.zero_le n,Nat.zero_le (b*m)]

theorem Expensive.direct {f : BooleanFunction n} (h : Expensive f s) :
    s < size f ∧ (Nat.sqrt s:ℝ) < maximumPrice {f} :=
  h (origin n) false f (by simp [edits,Variant])

end Coherent.Tagged

end QGCT.Masking
