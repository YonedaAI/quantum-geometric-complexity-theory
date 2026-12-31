module

public import QGCT.Walsh.Truncation

/-!
# Exact squared-error frontier for simultaneous rank and Euclidean norm budgets
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Walsh

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry (panel panel_truth panel_length panel_decode series_vars panel_read)
open QGCT.Swap (resources)
open Matrix
variable {d n p q t r : ℕ} {f : Word → Bool}

open Factorization
variable {B θ a : ℝ}

def possible (d r : ℕ) (B : ℝ) : Set ℝ :=
  {e | ∃ A : Board d, A.rank ≤ r ∧ Budget A B ∧ loss A (exactMatrix false) univ = e}

def optimum (d r : ℕ) (θ : ℝ) :=
  ((2:ℝ)^d)^2 - (2:ℝ)^d * r * (2*θ-θ^2)

theorem lower_price {e : ℝ} (h : e ∈ possible d r B) (hθ : θ ≤ 1) :
    ((2:ℝ)^d)^2 ≤ (2:ℝ)^d * credit r B θ (2^d) + e := by
  obtain ⟨A,hr,hb,rfl⟩ := h
  have hs := uniform hb hθ false univ
  have hu : (↑(univ : Finset (BitString d)).card:ℝ) = 2^d := by
    simp [BitString]
  rw [hu,←sq] at hs
  apply hs.trans
  have hh : (A.rank:ℝ) ≤ r := by exact_mod_cast hr
  unfold credit
  gcongr

theorem loss_exact (J : Fin r ↪ BitString (d+d)) (a : ℝ) :
    loss (approximation J a) (exactMatrix false) univ =
      optimum (d+d) r (a*2^d) := by
  have he : mass (approximation J a) univ = (2:ℝ)^(d+d) * (r*(a^2*2^(d+d))) := by
    unfold mass
    rw [sum_comm]
    simp [mass_row,BitString]
  have hp : pairing (approximation J a) false univ =
      (2:ℝ)^(d+d) * (r*(a*2^d)) := by
    simp [pairing,pairing_row,BitString]
  rw [expand,he,hp,optimum]
  have hc : (↑(univ : Finset (BitString (d+d))).card:ℝ) = 2^(d+d) := by simp [BitString]
  rw [hc,pow_add]
  ring

theorem attainable (hr : r ≤ 2^(d+d)) (ha : 0 ≤ a) (hb : a*r ≤ B) :
    optimum (d+d) r (a*2^d) ∈ possible (d+d) r B := by
  obtain ⟨J⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card (BitString (d+d)) by
      simpa [BitString,Fintype.card_fun] using hr)
  refine ⟨_,rank_le J a,?_,loss_exact J a⟩
  obtain ⟨S,inst,u,v,he,hu,hv⟩ := budget_le J a ha
  exact ⟨S,inst,u,v,he,fun i => (hu i).trans hb,fun i => (hv i).trans hb⟩

theorem frontier (hr : r ≤ 2^(d+d)) (ha : 0 ≤ a) (hb : a*r ≤ B)
    (hθ : a*2^d ≤ 1) (hs : a*r = B ∨ a*2^d = 1) :
    IsLeast (possible (d+d) r B) (optimum (d+d) r (a*2^d)) := by
  refine ⟨attainable hr ha hb,fun e he => ?_⟩
  have h := lower_price he hθ
  have ht : credit r B (a*2^d) (2^(d+d)) = r*(2*(a*2^d)-(a*2^d)^2) := by
    rw [credit,pow_add,Real.sqrt_mul_self (by positivity)]
    rcases hs with rfl|hs
    · ring
    rw [hs]
    ring
  rw [ht,←mul_assoc] at h
  exact sub_le_iff_le_add'.mpr h

theorem minimum (hr : r ≤ 2^(d+d)) (hpos : 0 < r) (hb : 0 ≤ B) :
    IsLeast (possible (d+d) r B) (optimum (d+d) r (min (B*2^d/r) 1)) := by
  let a := min (B/r) (1/(2:ℝ)^d)
  have hp : (0:ℝ) < r := by exact_mod_cast hpos
  have hq : (0:ℝ) < 2^d := by positivity
  have he : a*2^d = min (B*2^d/r) 1 := by
    have hh : B/r * 2^d = B*2^d/r := by ring
    have hl : 1/(2:ℝ)^d * 2^d = 1 := div_mul_cancel₀ _ hq.ne'
    rcases le_total (B/r) (1/(2:ℝ)^d) with h|h
    · have hs := mul_le_mul_of_nonneg_right h hq.le
      rw [hh,hl] at hs
      rw [show a = B/r from min_eq_left h,hh,min_eq_left hs]
    have hs := mul_le_mul_of_nonneg_right h hq.le
    rw [hh,hl] at hs
    rw [show a = 1/(2:ℝ)^d from min_eq_right h,hl,min_eq_right hs]
  rw [←he]
  refine frontier hr (by unfold a; positivity) ((le_div_iff₀ hp).mp (min_le_left ..))
    ((le_div_iff₀ hq).mp (min_le_right ..)) ?_
  rcases le_total (B/r) (1/(2:ℝ)^d) with h|h
  · left
    rw [show a = B/r from min_eq_left h,div_mul_cancel₀ _ hp.ne']
  right
  rw [show a = 1/(2:ℝ)^d from min_eq_right h,div_mul_cancel₀ _ hq.ne']
end QGCT.Walsh
