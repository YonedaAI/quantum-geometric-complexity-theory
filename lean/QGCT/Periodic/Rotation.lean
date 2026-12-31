module

public import QGCT.Periodic.Words
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Rotation and the universal return time
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


variable {A : Type*} {x : A → ℕ} {L d : ℕ}

def period (L : ℕ) := (Finset.range L).lcm (fun i => i+1)

instance period_ne (L : ℕ) : NeZero (period L) :=
  ⟨Finset.lcm_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _⟩

theorem period_pos (L : ℕ) : 0 < period L := Nat.pos_of_ne_zero (NeZero.ne _)

theorem dvd_period (hd : 0 < d) (hl : d ≤ L) : d ∣ period L := by
  cases d
  · exact (Nat.lt_irrefl _ hd).elim
  exact Finset.dvd_lcm (Finset.mem_range.mpr hl)

theorem Short.closed {B : Type*} {f : ℕ → B} (h : Short L f) :
    Function.Periodic f (period L) := by
  obtain ⟨d,hd,hl,hp⟩ := h
  obtain ⟨m,he⟩ := dvd_period hd hl
  rw [he,Nat.mul_comm]
  simpa using hp.nat_mul m

theorem Short.advance {B : Type*} {f : ℕ → B} (h : Short L f) (d : ℕ) :
    Short L (fun i => f (i+d)) := by
  obtain ⟨n,hn,hl,hp⟩ := h
  exact ⟨n,hn,hl,fun i => by dsimp; rw [show i+n+d = i+d+n by omega,hp]⟩

def slide (d : ℕ) (w : Space x L) : Space x L :=
  ⟨w.1,fun i => w.2.val (i+d),w.2.property.advance d⟩

theorem slide_add (b c : ℕ) (w : Space x L) : slide b (slide c w) = slide (b+c) w := by
  simp [slide,add_assoc]

theorem close (w : Space x L) : slide (period L) w = w := by
  have he : (fun i => w.2.val (i+period L)) = w.2.val := funext w.2.property.closed
  simp [slide,he]

def rot (x : A → ℕ) (L : ℕ) : Equiv.Perm (Space x L) where
  toFun := slide 1
  invFun := slide (period L - 1)
  left_inv w := by rw [slide_add,Nat.sub_add_cancel (period_pos L),close]
  right_inv w := by rw [slide_add,add_comm,Nat.sub_add_cancel (period_pos L),close]

theorem rotates (w : Space x L) (d : ℕ) : (rot x L ^ d) w = slide d w := by
  induction d with
  | zero => simp [slide]
  | succ d ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    exact (slide_add 1 d w).trans (by rw [add_comm])

theorem returns (x : A → ℕ) (L : ℕ) : rot x L ^ period L = 1 := by
  apply Equiv.ext
  intro w
  rw [rotates,close]
  rfl

end QGCT.Periodic
