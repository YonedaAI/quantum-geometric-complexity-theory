module

public import QGCT.Masking.QueryProfilePower

/-!
# Combining finite costs across usable powers and unrestricted tests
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

theorem full_mono (hn : n ≤ x) (hs : s ≤ x) :
    Free.paid n c u s ≤ Free.paid x c u x := by
  unfold Free.paid Cycles.paid reconstruction Game.samples
  gcongr

theorem at_full (α : ℝ) (hb : 2 ≤ b) (hc : 0 < c) :
    Transfer α (Joint.orders (Mixed.doubled W) c) (Joint.full W b) := by
  intro r
  let p := c+c+4
  refine ⟨fun x => tableBound x p + Free.paid x c (ceiling x p) x,?_,?_⟩
  · unfold tableBound Free.paid Cycles.paid reconstruction Game.samples ceiling
    fun_prop
  filter_upwards [eventually_ge_atTop 2] with n hn
  rintro t ⟨l,hl,hw⟩ x hx he f g _ h
  rcases lt_or_ge t p with ht|ht
  · exact (small_order hx he ht).weaken (Nat.le_add_right ..)
  have hp : 0 < p := by unfold p; omega
  have hu := ceiling_two he hp
  have hr : Resolves n (ceiling x p) (l/p) :=
    (ceiling_resolves he le_rfl hp ht).trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))))
  have hh : 1/b^n ≤ (1:ℝ)/2^n :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hb _)
  have hf := (h l _ hw).variable hn hc hh hu hr
  have hg := (h l _ hw).symm.variable hn hc hh hu hr
  apply PairBound.weaken _ (Nat.le_add_left ..)
  exact ⟨fun h => hf.1.trans (full_mono hx h),fun h => hf.2.trans (full_mono hx h),
    fun h => hg.1.trans (full_mono hx h),fun h => hg.2.trans (full_mono hx h)⟩

theorem Transfer.weaken (h : Transfer α U M)
    (hu : ∀ n, V n ⊆ U n) (hm : ∀ n f g, N n f g → M n f g) :
    Transfer α V N := by
  intro r
  obtain ⟨B,hB,hb⟩ := h r
  exact ⟨B,hB,hb.mono fun n hn t ht x hx he f g hg hh =>
    hn t (hu n ht) x hx he f g hg (hm n f g hh)⟩

theorem Transfer.union (h : Transfer α U M) (k : Transfer α V M) :
    Transfer α (Joint.union U V) M := by
  intro r
  obtain ⟨B,hB,hb⟩ := h r
  obtain ⟨A,hA,ha⟩ := k r
  refine ⟨fun x => B x+A x,by fun_prop,?_⟩
  filter_upwards [hb,ha] with n hn hm
  rintro t (ht|ht) x hx he f g hg hh
  · exact (hn t ht x hx he f g hg hh).weaken (Nat.le_add_right ..)
  exact (hm t ht x hx he f g hg hh).weaken (Nat.le_add_left ..)

theorem Transfer.low (h : ∀ c, 0 < c → c ≤ j → Transfer α (Joint.orders W c) M) :
    Transfer α (Joint.limited (Joint.orders W) j) M := by
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ => 0,by fun_prop,Eventually.of_forall ?_⟩
    rintro _ _ ⟨c,hc,hl,_⟩
    omega
  | succ j ih =>
    have hu := ih (fun c hp hl => h c hp (Nat.le_succ_of_le hl))
    apply (hu.union (h (j+1) (by omega) le_rfl)).weaken _ (fun _ _ _ hh => hh)
    rintro n d ⟨c,hc,hl,he⟩
    rcases Nat.eq_or_lt_of_le hl with rfl|hm
    · exact Or.inr he
    exact Or.inl ⟨c,hc,by omega,he⟩

theorem Transfer.power (h : ∀ c, 0 < c → 2^(c+1) ≤ b^2 → Transfer α (Joint.orders W c) M) :
    Transfer α (Mixed.admitted W b) M := by
  obtain ⟨j,_,he⟩ := Mixed.cutoff b
  apply (Transfer.low (W := W) (j := j) (fun c hp hl => h c hp ((he c hp).mp hl))).weaken _
    (fun _ _ _ hh => hh)
  rintro n d ⟨c,hc,hp,hl⟩
  exact ⟨c,hp,(he c hp).mpr hl,hc⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
