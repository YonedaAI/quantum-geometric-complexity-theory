module

public import QGCT.NameGrowth.Typical

/-!
# Typical errors still carry the full second term

We keep the supports whose upper tail at one or several cutoffs
is within the specified tolerance. Removing exceptions at finitely
many fixed cutoffs preserves the two leading terms.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Real Finset
open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.SatEntropy QGCT.Quantum.SatRobust
open scoped Topology Classical

namespace QGCT.NameGrowth

def near (c : ℕ) (x δ : ℝ) (L : ℕ) (F : Finset (Finset ℕ)) :=
  F.filter fun S => |deviation x L S - profile c x| < δ

variable {c : ℕ} {F : ℕ → Finset (Finset ℕ)}

theorem Populated.near_half (h : Populated c F) {x δ : ℝ} (hx : 0 ≤ x) (hd : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, (F L).card ≤ 2 * (near c x δ L (F L)).card := by
  obtain ⟨η,hη,he⟩ := h.typical x hx δ hd
  have ht := (tendsto_exp_neg_atTop_nhds_zero.comp (root_grows.const_mul_atTop hη))
  filter_upwards [he,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with L he ht
  have hprod : exp (-η * √(L:ℝ)) ≤ 1/2 := by
    rw [neg_mul]
    exact le_of_lt ht
  have hs : ((far c x δ L (F L)).card : ℝ) ≤ (F L).card * (1/2:ℝ) :=
    he.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
  have hm : 2 * (far c x δ L (F L)).card ≤ (F L).card := by
    exact_mod_cast (show 2 * ((far c x δ L (F L)).card:ℝ) ≤ (F L).card by linarith)
  have eq : (near c x δ L (F L)).card + (far c x δ L (F L)).card = (F L).card := by
    simpa only [near,far,not_lt] using
      (F L).card_filter_add_card_filter_not (fun S => |deviation x L S - profile c x| < δ)
  omega

theorem Populated.near_populated (h : Populated c F) {x δ : ℝ}
    (hx : 0 ≤ x) (hd : 0 < δ) :
    Populated c (fun L => near c x δ L (F L)) := by
  apply Sharp.populated
  · apply h.2.polynomial (a:=2) (b:=1) h.2.eventually_pos
    filter_upwards [h.near_half hx hd] with L hL
    rw [pow_one]
    refine ⟨hL.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
    exact (card_le_card (filter_subset _ _)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  filter_upwards [h.1] with L hL
  exact (filter_subset _ _).trans hL.1

def nearAll (c : ℕ) (cuts : Finset ℝ) (δ : ℝ) (L : ℕ) (F : Finset (Finset ℕ)) :=
  F.filter fun S => ∀ x ∈ cuts, |deviation x L S - profile c x| < δ

theorem Populated.finite (h : Populated c F) (cuts : Finset ℝ)
    (hx : ∀ x ∈ cuts, 0 ≤ x) {δ : ℝ} (hd : 0 < δ) :
    Populated c (fun L => nearAll c cuts δ L (F L)) := by
  induction cuts using Finset.induction_on with
  | empty => simpa [nearAll] using h
  | @insert x t hn ih =>
    have ht := ih (fun y hy => hx y (mem_insert_of_mem hy))
    have hp := ht.near_populated (hx x (mem_insert_self x t)) hd
    convert hp using 1
    funext L
    ext S
    simp [near,nearAll,and_comm,and_left_comm]

def mistakes {σ : ℕ → Signature} (C : ∀ L : ℕ, Circuit (σ L) L 1)
    (B : ∀ L, Interpretation (σ L) Bool) (L : ℕ) :=
  (wrong (C L) (B L)).image keys

theorem bulk_errors {σ : ℕ → Signature} (C : ∀ L : ℕ, Circuit (σ L) L 1)
    (B : ∀ L, Interpretation (σ L) Bool)
    (hh : ∀ᶠ L in atTop, (C L).FanInAtMost 2 ∧ (C L).size + 426 ≤ L)
    (cuts : Finset ℝ) (hx : ∀ x ∈ cuts, 0 ≤ x) {δ : ℝ} (hd : 0 < δ) :
    Populated 11 (fun L => nearAll 11 cuts δ L (mistakes C B L)) :=
  (errors_populated C B hh).finite cuts hx hd

end QGCT.NameGrowth
