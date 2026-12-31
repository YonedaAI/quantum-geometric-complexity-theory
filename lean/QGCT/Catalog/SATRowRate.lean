module

public import QGCT.Catalog.SATRowUpper

/-!
# The robust leading term for whole families of error allowances

Let n=d−r be the number of constrained second-address bits at the
largest allowance. If the total input length is bounded by qn, then
for every t≤r the optimal cost has leading term read(d,p,t) times
the binary length of read(d,p,t). One common negative word witnesses
the lower estimates simultaneously.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Rows

open Paired

variable {r q t : ℕ}

theorem scalar {n : ℕ} (hn : 100*(q+1)^2 ≤ n) : q*n.size ≤ n := by
  have hh := Census.small_error n q hn
  exact (Nat.mul_le_mul (by omega : q ≤ 2*q)
    ((Nat.size_le_size (Nat.le_add_right n 3)).trans (Nat.le_add_right _ 7))).trans hh

theorem common (hn : 100*(q+1)^2 ≤ d-r) (hm : span d p ≤ q*(d-r)) :
    ∃ i : Name d, ∀ t ≤ r, ∀ L, Handles L p t i →
      read d p t * Census.width (d-r) ≤ price L (span d p) := by
  let n := d-r
  have ha : 100 ≤ n := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (q+1)^2)).trans hn
  by_cases hw : 0 < Census.width n
  · let u := Census.width n-1
    let h := n/2
    have hu : 16*(Census.bits u+1)+203 ≤ n := by
      have hu := Census.width_works hw
      unfold Census.start Census.exponent at hu
      unfold u
      omega
    have he : Census.bits u+h+r < d := by
      unfold h n at *
      omega
    have hp : fee d p 0 u ≤ 8*(h*(h-1)) := by
      have ht : u+1 ≤ n.size := by unfold u; rw [Nat.sub_add_cancel hw]; unfold Census.width; omega
      calc
        _ ≤ (q*n)*n.size := Nat.mul_le_mul ((read_le d p 0).trans hm) ht
        _ = n*(q*n.size) := by ring
        _ ≤ n*n := Nat.mul_le_mul_left _ (scalar hn)
        _ ≤ (2*h+1)*(2*h+1) := Nat.mul_le_mul (by unfold h; omega) (by unfold h; omega)
        _ ≤ _ := by
          have hh : 20 ≤ h := by unfold h; omega
          have hx : h = h-1+1 := by omega
          nlinarith [Nat.mul_le_mul_left h hx.le,Nat.mul_le_mul_left h hx.ge]
    obtain ⟨i,hi⟩ := simultaneous he hp
    refine ⟨i,fun t ht L hL => ?_⟩
    have hv := hi t ht L hL
    rw [fee,show u+1 = Census.width (d-r) from Nat.sub_add_cancel hw] at hv
    exact hv
  exact ⟨⟨0,Nat.two_pow_pos _⟩,fun _ _ _ _ => by
    change _ * Census.width n ≤ _
    simp [Nat.eq_zero_of_not_pos hw]⟩

theorem dig_bound (ht : t ≤ r) (hm : span d p ≤ q*(d-r)) :
    (read d p t).size - ((read d p t).size+3).size - (q.size+7) ≤ Census.width (d-r) := by
  have ha : d-r ≤ read d p t := by unfold read distance; omega
  have hb := Nat.size_le_size ha
  have hc : (read d p t).size ≤ q.size + (d-r).size := by
    rw [Nat.size_le,pow_add]
    have h₁ : q < 2^q.size := Nat.size_le.mp le_rfl
    have h₂ : d-r < 2^(d-r).size := Nat.size_le.mp le_rfl
    exact ((read_le _ _ _).trans hm).trans_lt
      ((Nat.mul_le_mul_right _ h₁.le).trans_lt (Nat.mul_lt_mul_of_pos_left h₂ (Nat.two_pow_pos _)))
  have hh := Nat.size_le_size (Nat.add_le_add_right hb 3)
  unfold Census.width
  omega

theorem window (ht : t ≤ r) (hn : 100*(q+1)^2 ≤ d-r) (hm : span d p ≤ q*(d-r)) :
    let n := read d p t
    n*(n.size - (n.size+3).size - (q.size+7)) ≤ cost d p t ∧
      cost d p t ≤ (n+1)*(n.size+3) := by
  obtain ⟨i,hi⟩ := common hn hm
  obtain ⟨L,hb,hL⟩ := cost_le.mp (le_refl (cost d p t)) i
  refine ⟨(Nat.mul_le_mul_left _ (dig_bound ht hm)).trans
    ((hi _ ht _ hL).trans (price_le.mpr hb)),?_⟩
  refine (cost_le.mpr (upper d p t)).trans ?_
  rw [Census.upper,Nat.mul_comm]
  apply Nat.mul_le_mul_left
  rw [Nat.size_le,pow_add]
  have hh : read d p t < 2^(read d p t).size := Nat.size_le.mp le_rfl
  omega

end Rows

end QGCT.Catalog.Split
