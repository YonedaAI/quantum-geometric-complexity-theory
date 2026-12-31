module

public import QGCT.Routing.Exponent

/-!
# Polynomial many binary marks and polynomial row address length
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Routing

open Cslib QGCT.Cycles QGCT.Cycles.Switching
variable {I X J : Type*} {n : ℕ}

open EncodableSize Cslib.Complexity
variable (D : Description) {r : ℕ → ℕ}

theorem small_choices (hr : PolynomiallyBounded r) :
    EncodableSize (fun m => Fintype.card (Choice m (r m))) := by
  have hb : PolynomiallyBounded (fun m => Catalog.bits m (r m)) :=
    (Centered.polynomial_width hr).mono_of_le fun _ => Nat.le_succ _
  exact ((power hb).mul (of_poly (PolynomiallyBounded.id.add hr))).mono
    (fun n => choice_card _ _)

theorem small_examples :
    EncodableSize (fun m => Fintype.card (Example D m)) := by
  have hw : PolynomiallyBounded (fun m => D.length.eval m) := by fun_prop
  simp only [Example,Fintype.card_prod,BitString,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_option]
  exact (power PolynomiallyBounded.id).mul ((power hw).add (fixed 1))

theorem rows_small (hr : PolynomiallyBounded r) :
    EncodableSize (fun m => Fintype.card (Rows D m (r m))) := by
  have hchoice := small_choices hr
  have hex := small_examples D
  have hw : EncodableSize (fun m => Fintype.card (BitString (D.length.eval m))) := by
    simp only [BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact power (by fun_prop)
  have hspan := (hex.add (fixed 2)).mul
    ((hchoice.add hchoice).add (hchoice.mul (hex.mul hw)))
  simp only [Rows,row_count]
  exact (((fixed 2).mul hspan).add (fixed 2)).mul
    (((fixed 2).add (hchoice.mul (hex.add (fixed 1)))).add (fixed 1))

theorem polynomial_rows (hr : PolynomiallyBounded r) :
    PolynomiallyBounded (fun n => Nat.clog 2 (Fintype.card (Rows D n (r n)))) :=
  (rows_small D hr).bits

theorem polynomial_marks (hr : PolynomiallyBounded r) :
    PolynomiallyBounded (fun n => Nat.clog 2 (Fintype.card (Tags D n (r n)))) := by
  have he (m : ℕ) : Fintype.card (Tags D m (r m)) =
      Fintype.card (Rows D m (r m)) * 2 := by rw [Fintype.card_prod];simp
  simp only [he]
  exact ((rows_small D hr).mul (fixed 2)).bits
end QGCT.Routing
