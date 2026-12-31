module

public import QGCT.Prefix.Networks
public import QGCT.Routing.Width

/-!
# Polynomial row addresses and polynomially many Frobenius marks for the prefix panels
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

open EncodableSize

theorem input_count : Fintype.card (Input m) ≤ (m+1) * 2^m := by
  change Fintype.card (Σ l : Fin (m+1), BitString l.val) ≤ _
  rw [Fintype.card_sigma]
  simp only [BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  refine le_trans (Finset.sum_le_sum (g:=fun _ => 2^m)
    (fun i _ => Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt))) ?_
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,le_refl]

theorem inputs_size : EncodableSize (fun n => Fintype.card (Input n)) :=
  ((of_poly (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1))).mul
    (power PolynomiallyBounded.id)).mono input_count

theorem proofs_size : EncodableSize (fun m => Fintype.card (ProofBits D m)) := by
  simp only [ProofBits,BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact power (by fun_prop)

theorem requests_size : EncodableSize (fun n => Fintype.card (Request D n)) := by
  simp only [Request,Fintype.card_prod,Fintype.card_option]
  exact inputs_size.mul ((proofs_size D).add (fixed 1))

abbrev Places := Sites (network D c m) finish

variable {f : ℕ → ℕ}

theorem rows_size (h : EncodableSize f) :
    EncodableSize (fun m => Fintype.card (Places D (f m) m)) := by
  have hx := requests_size D
  have hw := proofs_size D
  have hs := (hx.add (fixed 2)).mul ((h.add h).add (h.mul (hx.mul hw)))
  have hh (u : ℕ) : Fintype.card (Places D (f u) u) =
      (2*spanLength (f u) (Fintype.card (Request D u)) (Fintype.card (ProofBits D u))+2) *
        (2 + (f u)*(Fintype.card (Request D u)+1)+1) := by
    simpa only [Fintype.card_fin] using! (Routing.row_count (exam D (f u) u))
  simp only [hh]
  exact (((fixed 2).mul hs).add (fixed 2)).mul
    (((fixed 2).add (h.mul (hx.add (fixed 1)))).add (fixed 1))

theorem polynomial_rows (h : PolynomiallyBounded f) :
    PolynomiallyBounded (fun m => Nat.clog 2 (Fintype.card (Places D (f m) m))) :=
  (rows_size D (of_poly h)).bits

theorem polynomial_marks (h : PolynomiallyBounded f) :
    PolynomiallyBounded (fun m => Nat.clog 2 (Fintype.card (Places D (f m) m × (Unit → Bool)))) := by
  have he (m : ℕ) : Fintype.card (Places D (f m) m × (Unit → Bool)) =
      Fintype.card (Places D (f m) m) * 2 := by rw [Fintype.card_prod];simp
  simp only [he]
  exact ((rows_size D (of_poly h)).mul (fixed 2)).bits
end QGCT.Prefix
