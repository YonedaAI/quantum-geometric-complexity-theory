module

public import QGCT.Centered.Menus
public import QGCT.Centered.Universal

/-!
# Equal input and label widths with an explicit baseline
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Matrix Cslib
open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber

open QGCT.Transport QGCT.Refinement
variable {n j k d t : ℕ}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H
local notation "V" => (Q → BitString n)
local notation "Index" => CosetSection H × BooleanFunction j × Gal(Extension K p l / K)
variable {F G : BitString n → BitString j}
set_option synthInstance.maxSize 1024

local notation "Γ" => Gal(Extension K p l / K)

variable {α : Type*} {L : ℕ} [NeZero t]
    (T : Menu α L t) (e : BitString n ≃ Row L t)

def menuRank (S : Set α) : ℕ :=
  loss h (e.symm ∘ inputTag T S ∘ e) (e.symm ∘ outputTag T S ∘ e)

variable {T} {cost : Set α → ℕ}

include h in
theorem menu_minimum (hc : Covers T cost) (hb : ∀ S, cost S ≤ L) (S : Set α) :
    IsLeast (distances h (e.symm ∘ inputTag T S ∘ e) (e.symm ∘ outputTag T S ∘ e))
      (menuRank h T e S) := by
  obtain ⟨c,_⟩ := menu_clock hc hb S
  let U := c.rename e e.symm
  exact minimum h (counts_iff.mpr ⟨U.move,U.link⟩)

theorem menu_formula (hc : Covers T cost) (hb : ∀ S, cost S ≤ L) (S : Set α) :
    2*t * menuRank h T e S + (Fintype.card V + ((L - cost S)*(2*t))^Fintype.card Q) =
      2*t * Fintype.card V := by
  obtain ⟨c,he⟩ := menu_clock hc hb S
  have hx := Clock.price h (c.rename e e.symm)
  rw [Clock.short_rename,he] at hx
  exact hx

theorem menu_index (hc : Covers T cost) (hb : ∀ S, cost S ≤ L) (hd : Fintype.card Q = 1)
    (S : Set α) :
    menuRank h T e S = 2*L*(t-1) + cost S := by
  have hx := menu_formula h e hc hb S
  have he : Fintype.card V = L * (2*t) := by
    rw [Fintype.card_fun,hd,pow_one,Fintype.card_congr e]
    simp [Row,mul_comm t]
  rw [hd,pow_one,he, Nat.sub_mul] at hx
  have hz := Nat.mul_le_mul_right (2*t) (hb S)
  have ht : t-1+1=t := Nat.sub_add_cancel (NeZero.pos t)
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) (NeZero.pos t))
  have heq : 2*t*(L*(2*t)) + cost S * (2*t) =
      2*t*(2*L*(t-1)+cost S) + L*(2*t) + L*(2*t) := by
    generalize hpred : t-1 = x at *
    rw [← ht]
    ring
  omega
end QGCT.Centered
