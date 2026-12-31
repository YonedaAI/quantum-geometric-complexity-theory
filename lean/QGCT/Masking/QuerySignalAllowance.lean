module

public import QGCT.Masking.QuerySignalAlignment

/-!
# Transfer with a width-dependent edit allowance
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

theorem repairCost_mono (hn : n≤x) (hq : q≤x) (hs : s≤y) :
    repairCost n q r s ≤ repairCost x x r y := by
  induction r generalizing s y with
  | zero => rw [repairCost,repairCost]; gcongr
  | succ r ih =>
    rw [repairCost,repairCost]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul hn
    exact Nat.add_le_add_right (ih (by gcongr)) _

theorem repairCost_poly (r : ℕ) (hB : PolynomiallyBounded B) :
    PolynomiallyBounded (fun x => repairCost x x r (B x)) := by
  induction r generalizing B with
  | zero => simp only [repairCost]; fun_prop
  | succ r ih =>
    have ht := ih (B := fun x => 2*(x+B x)+4) (by fun_prop)
    simp only [repairCost]
    fun_prop

theorem Aligned.bound (h : Aligned q r f g) (hn : n≤x) (hq : q≤x) :
    PairBound f g x (repairCost x x r x) := by
  have hu := repairCost_mono (r := r) hn hq (le_refl x)
  exact ⟨fun hs => (h.cost hs gate (.inl rfl)).trans hu,
    fun hs => (h.cost hs price (.inr rfl)).trans hu,
    fun hs => (h.symm.cost hs gate (.inl rfl)).trans hu,
    fun hs => (h.symm.cost hs price (.inr rfl)).trans hu⟩

theorem complete_bound (hn : n≤x) (he : 2^n ≤ ceiling x p) :
    PairBound f g x (tableBound x p) := by
  have hh (u : BooleanFunction n) : size u ≤ tableBound x p := truth_table hn he
  have hu (u : BooleanFunction n) : batchSize u ≤ size u :=
    Nat.ceil_le.mpr (maximum_complexity _)
  exact ⟨fun _ => hh _,fun _ => (hu f).trans (hh f),fun _ => hh _,fun _ => (hu g).trans (hh g)⟩

theorem excess (hm : m≤n) (hp : n ≤ (n-m)*p) (hn : n ≤ x) (hq : q ≤ x)
    (he : 2^n ≤ 2*(n+1)*q*2^m) : 2^n ≤ ceiling x (2*p) := by
  have hv : 2^(n-m) ≤ 2*(n+1)*q := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^m)
    rw [← pow_add,Nat.sub_add_cancel hm]
    exact he
  have hw : 2*(n+1)*q ≤ (x*2)^2 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hn 1)) hq).trans
    nlinarith only [Nat.le_self_pow (by decide : 2≠0) x]
  unfold ceiling
  rw [pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0<2) hp).trans
    (by rw [pow_mul]; exact Nat.pow_le_pow_left (hv.trans hw) _)

theorem margin (hα : 0<α) (hl : α<1) :
    ∃ p, ∀ᶠ n in atTop, n ≤ (n-width α n)*p := by
  obtain ⟨p,_,hp⟩ := wide (sub_pos.mpr hl)
  refine ⟨p,?_⟩
  filter_upwards [hp] with n hn
  apply hn.trans
  apply Nat.mul_le_mul_right
  apply Nat.le_sub_of_add_le
  have hh : (width (1-α) n:ℝ)+(width α n:ℝ) ≤ n := by
    have h := sub_pos.mpr hl
    exact (add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))).trans
      (by linarith)
  exact_mod_cast hh

end Coherent.Quotients.Fusion

end QGCT.Masking
