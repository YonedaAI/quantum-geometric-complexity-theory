module

public import QGCT.Gap.ArcPremium

/-!
# A strict gain on dense connected clutters

There is a positive gap above the output count plus graph
rank once the number of outputs is at least the number
of tests. Rounding up then proves the extra gate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc.Products

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {F : Finset (Finset (Fin n))} {A B : Finset (Fin n)} {i j : Fin n}
  {G : SimpleGraph (Fin n)}

open SimpleGraph

def scale (n e : ℕ) := (e-1)*n+1

theorem scale_pos (n e : ℕ) : 0 < scale n e := Nat.succ_pos _

namespace Clutter

variable (h : Clutter F) (hc : (incidence F).Connected) (hs : ∀ A ∈ F, 2 ≤ A.card)

def strictPrice : SubmodPrice n (scale n F.card) := by
  let P := h.demand.root (linked F) hc
  let R := Rooted.sumPrice P
  let a := F.card-1
  refine ⟨fun S => a * R.value S + value F S,
    fun _ _ he => Nat.add_le_add (Nat.mul_le_mul_left _ (R.mono he)) (value_mono _ he),
    by simp [R.free,value_free hs],?_,?_⟩
  · intro S T
    have hr := Nat.mul_le_mul_left a (R.submod S T)
    rw [Nat.mul_add,Nat.mul_add] at hr
    have := value_square F S T
    omega
  intro S o v hv
  change a * R.value _ + value F _ ≤ a * R.value _ + value F _ + (a*n+1)
  rcases h.value_step S o v hv with hu|⟨hf,hu⟩
  · have hr := Nat.mul_le_mul_left a (R.step S o v hv)
    rw [Nat.mul_add] at hr
    omega
  have hr : R.value (insert (applyGate o v) S) + 1 ≤ R.value S + n :=
    Rooted.discount P hc.nonempty S o v hv hf hu
  have hm := Nat.mul_le_mul_left a hr
  rw [Nat.mul_add,Nat.mul_add,mul_one] at hm
  have he := value_first (S:=S) hf
  have ha : F.card ≤ a+1 := by unfold a; omega
  omega

include h hc hs

theorem strict_full :
    scale n F.card * (F.card + (n-1)) + 2*F.card ≤
      (h.strictPrice hc hs).value (goals F) + (F.card + (n-1)) := by
  let P := h.demand.root (linked F) hc
  have hr := Nat.mul_le_mul_left (F.card-1) (Rooted.sum_total P)
  rw [goals_card,← Nat.mul_assoc] at hr
  change _ ≤ (F.card-1) * (Rooted.sumPrice P).value (goals F) + value F (goals F) + _
  rw [scale,Nat.add_mul,one_mul,value_full]
  omega

theorem premium (hd : n ≤ F.card) :
    scale n F.card * (F.card + (n-1)) + (F.card + 1 - n) ≤
      (h.strictPrice hc hs).value (goals F) := by
  obtain ⟨i⟩ := hc.nonempty
  have := i.isLt
  have hp := h.strict_full hc hs
  omega

theorem gain (hd : n ≤ F.card) :
    ((F.card + (n-1) : ℕ):ℝ) + (↑(F.card + 1 - n : ℕ) : ℝ) / scale n F.card ≤
      maximumPrice (goals F) := by
  have hb : (0:ℝ) < scale n F.card := by exact_mod_cast scale_pos n F.card
  refine le_trans ?_ (price_le_maximum (h.strictPrice hc hs) (scale_pos _ _) _)
  rw [le_div_iff₀ hb,add_mul,div_mul_cancel₀ _ hb.ne',mul_comm]
  exact_mod_cast h.premium hc hs hd

theorem premium_batch (hd : n ≤ F.card) (N : ℕ) :
    N * (scale n F.card * (F.card + (n-1)) + (F.card + 1 - n)) ≤
      batchCost (goals F) N * scale n F.card :=
  (Nat.mul_le_mul_left N (h.premium hc hs hd)).trans
    (price_le_batch (h.strictPrice hc hs) (scale_pos _ _) _ _)

theorem dense_lower (hd : n ≤ F.card) : F.card + n ≤ poolCost (goals F) := by
  have hu := h.premium_batch hc hs hd 1
  rw [one_mul,batchCost_one,Nat.mul_comm (poolCost _)] at hu
  have hb : scale n F.card * (F.card + (n-1)) < scale n F.card * poolCost (goals F) :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega)) hu
  have := Nat.lt_of_mul_lt_mul_left hb
  omega

end Clutter

end QGCT.Gap.Library.Arc.Products
