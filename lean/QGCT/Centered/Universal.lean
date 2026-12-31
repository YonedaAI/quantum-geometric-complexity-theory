module

public import QGCT.Centered.Formula
public import QGCT.Langlands.ArithmeticComparison

/-!
# Exact realization over the quadratic constant field
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Cslib Matrix QGCT.Transport QGCT.GeometricComplexity QGCT.Cycles
variable {α Λ I J : Type*} {t : ℕ}

open FiniteField QGCT.Langlands.Arithmetic

def rowCode (a b : ℕ) : BitString (a+b+1) ≃ Row (2^a) (2^b) :=
  Fintype.equivOfCardEq (by
    simp only [Row,BitString,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin,pow_add,pow_one,mul_assoc])

def tagCode (α : Type*) [Fintype α] [DecidableEq α] (a b : ℕ) :
    Tag α (2^a) (2^b) ≃ BitString (a+b+Fintype.card α) :=
  Fintype.equivOfCardEq (by
    simp only [Tag,BitString,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin,pow_add,mul_assoc])

section
variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (r : ℕ) [NeZero r]
local notation "G" => Gal(Extension k p r / k)
local notation "Whole" => (⊤ : Subgroup G)

theorem full_even (hr : 2 ∣ r) : 2 ∣ Nat.card Whole := by
  have h := index_mul_card k p r Whole
  rw [Subgroup.index_top,one_mul] at h
  rw [h]
  exact hr

theorem one_slot [Fintype (G ⧸ Whole)] : Fintype.card (G ⧸ Whole) = 1 := by
  rw [Fintype.card_eq_nat_card,← Subgroup.index_eq_card,Subgroup.index_top]

variable [Fintype α] [DecidableEq α] {a b : ℕ}

def fullCharge (hr : 2 ∣ r) (B : Stack α (2^a) (2^b)) (S : Set α) :=
  raw (H:=Whole) (full_even k p r hr) B (rowCode a b) (tagCode α a b) S

theorem full_table (hr : 2 ∣ r) (cost : Set α → ℕ) (hm : Monotone cost) (hz : cost ∅ = 0)
    (hb : ∀ S, cost S ≤ 2^a) (hs : Fintype.card α ≤ b) :
    ∃ B : Stack α (2^a) (2^b),
      Realizes B cost ∧ ∀ S, fullCharge k p r hr B S = fullCharge k p r hr B ∅ + cost S := by
  obtain ⟨B,hB⟩ := realize cost hm hz hb (Nat.pow_le_pow_right (by decide : 0<2) hs)
  exact ⟨B,hB,index_one (H:=Whole) (full_even k p r hr) B (rowCode a b) (tagCode α a b)
    hB hz hb (one_slot k p r)⟩
end

variable [Fintype α] [DecidableEq α] {a b : ℕ}

def charge (B : Stack α (2^a) (2^b)) (S : Set α) :=
  fullCharge (ZMod 2) 2 2 (dvd_refl 2) B S

/-- One fixed set of binary marks and baseline tags realizes the entire
monotone table. The constant is the price visible before any wire is read. -/
theorem universal (cost : Set α → ℕ) (hm : Monotone cost) (hz : cost ∅ = 0)
    (hb : ∀ S, cost S ≤ 2^a) (hs : Fintype.card α ≤ b) :
    ∃ B : Stack α (2^a) (2^b),
      Realizes B cost ∧ ∀ S, charge B S = charge B ∅ + cost S :=
  full_table (ZMod 2) 2 2 (dvd_refl 2) cost hm hz hb hs
end QGCT.Centered
