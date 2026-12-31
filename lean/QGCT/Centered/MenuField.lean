module

public import QGCT.Centered.MenuPrice

/-!
# Explicit correction rank at the full quadratic subgroup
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
variable {a b : ℕ}

section
variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (r : ℕ) [NeZero r]
local notation "G" => Gal(Extension k p r / k)
local notation "Whole" => (⊤ : Subgroup G)

def fullMenu (hr : 2 ∣ r) (T : Menu α (2^a) (2^b)) (S : Set α) :=
  menuRank (H:=Whole) (full_even k p r hr) T (rowCode a b) S

theorem full_menu (hr : 2 ∣ r) {T : Menu α (2^a) (2^b)} {c : Set α → ℕ}
    (hc : Covers T c) (hb : ∀ S, c S ≤ 2^a) (S : Set α) :
    fullMenu (a:=a) (b:=b) k p r hr T S = 2*2^a*(2^b-1) + c S :=
  menu_index (H:=Whole) (full_even k p r hr) (rowCode a b) hc hb (one_slot k p r) S
end

def readout (T : Menu α (2^a) (2^b)) (S : Set α) :=
  fullMenu (a:=a) (b:=b) (ZMod 2) 2 2 (dvd_refl 2) T S

theorem readout_eq {T : Menu α (2^a) (2^b)} {c : Set α → ℕ}
    (hc : Covers T c) (hb : ∀ S, c S ≤ 2^a) (S : Set α) :
    readout (a:=a) (b:=b) T S = 2*2^a*(2^b-1) + c S :=
  full_menu (a:=a) (b:=b) (ZMod 2) 2 2 (dvd_refl 2) hc hb S
end QGCT.Centered
