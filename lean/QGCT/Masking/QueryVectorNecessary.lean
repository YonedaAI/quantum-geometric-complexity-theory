module

public import QGCT.Masking.QueryVectorBroadcast

/-!
# Every active width must be affordable at truth-table scale below the transition
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

def FullOn (A W : ℕ → ℕ) :=
  Fits A (fun n => if W n = 0 then 0 else 2^n)

theorem FullOn.of_fraction {p : ℕ} (hA : Base A) (hp : 0<p)
    (h : Fits A (fun n => if W n = 0 then 0 else fraction p n)) : FullOn A W := by
  apply (hA.apply h (show PolynomiallyBounded (fun z => ceiling z p) by
    unfold ceiling
    fun_prop)).weaken
  filter_upwards with n
  split_ifs with hn
  · exact Nat.zero_le _
  exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ _)).trans
    (ceiling_exp (t:=p-1) (by rw [Nat.sub_add_cancel hp];exact le_rfl) (by omega))

theorem Gap.one {M : Magnitude.Tests} {r s : ℕ} (h : Gap M n m r s d l) :
    ∃ f g, size g ≤ s ∧ Tree m r g ∧ M n f g ∧ HardBall f d d d := by
  obtain ⟨X,g,hg,hc,ht,hm,hh⟩ := h
  obtain ⟨f,hf,hb⟩ := (Set.ncard_pos (Set.toFinite _)).mp ((by positivity : 0<2^l).trans_le hh)
  exact ⟨f,g,hc,ht,hm f hf g hg,hb⟩

theorem Mode.Retained.full {π : Mode} (h : π.Retained A W α k v b u a)
    (hA : Base A) (hg : Everywhere α 1 (broadcast k v b u a)) : FullOn A W := by
  obtain ⟨B,hB,p,hp,he⟩ := hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  choose! f g hfg using fun n hn => Gap.one (hN n hn)
  let X : Sequences W := fun n => burst (W n) (f n)
  let Y : Sequences W := fun n => burst (W n) (g n)
  have hy : π.Small A Y := by
    apply (hA.poly hB).weaken
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (π.burst_le (g n) _).trans (hfg n hn).1
  have hx : π.Small A X := by
    apply (h X Y ?_).mpr hy
    filter_upwards [eventually_ge_atTop N] with n hn
    exact ⟨fun _ => (hfg n hn).2.1,(hfg n hn).2.2.1 (W n)⟩
  apply FullOn.of_fraction hA hp
  apply Fits.weaken hx
  filter_upwards [eventually_ge_atTop N] with n hn
  split_ifs with hw
  · exact Nat.zero_le _
  exact (π.hard (hfg n hn).2.2.2).le.trans (π.burst_lower hw (f n))

theorem Mode.Retained.necessary {π : Mode} (h : π.Retained A W α k v b u a)
    (hA : Base A) (hα : 0<α) (hl : α<1) (hv : 0<v) (hb : 0<b) (hu : 0<u)
    (ha : 0<a) (hs : u*a<(2:ℝ)^α) : 2≤v*b ∨ 4≤k ∨ FullOn A W := by
  by_cases hr : 2≤v*b
  · exact Or.inl hr
  by_cases hk : 4≤k
  · exact Or.inr (Or.inl hk)
  exact Or.inr (Or.inr (h.full hA
    (persistent_gap hα hl hv hb hu ha (by omega) (lt_of_not_ge hr) hs)))

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
