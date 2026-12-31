module

public import QGCT.Contrast.Readout
public import QGCT.Contrast.OrderRank

/-!
# A two-way representation preserves rank and the exact factorization budget
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Factorization
variable {I J K L : Type} {U : Matrix I J ℝ} {V : Matrix K L ℝ} {b : ℝ}

/-- Selection allows repetitions and a change of sign on any row. -/
structure Reads (U : Matrix I J ℝ) (V : Matrix K L ℝ) where
  r : I → K
  s : J → L
  p : I → ℝ
  unit : ∀ i, |p i| = 1
  eq : U = read r s p V

theorem Reads.budget (d : Reads U V) (hb : Budget V b) : Budget U b :=
  d.eq.symm ▸ read_budget d.r d.s d.unit hb

def Reads.reverse (d : Reads U V) (hr : Function.Surjective d.r)
    (hs : Function.Surjective d.s) : Reads V U where
  r := Function.surjInv hr
  s := Function.surjInv hs
  p i := d.p (Function.surjInv hr i)
  unit _ := d.unit _
  eq := by
    ext i j
    have hp : d.p (Function.surjInv hr i) * d.p (Function.surjInv hr i) = 1 := by
      rw [←sq,←sq_abs,d.unit,one_pow]
    have hu (a b) : U a b = d.p a * V (d.r a) (d.s b) :=
      congrArg (fun X => X a b) d.eq
    simp only [read,Matrix.of_apply,hu,Function.surjInv_eq,←mul_assoc,hp,one_mul]

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
omit [Fintype K] in
theorem Reads.rank (d : Reads U V) : U.rank ≤ V.rank :=
  d.eq.symm ▸ read_rank d.r d.s d.p V

theorem Reads.l1_eq (d : Reads U V) (w : Matrix I J ℝ) (A : Matrix K L ℝ) :
    l1 w U (read d.r d.s d.p A) = l1 (push d.r d.s w) V A := by
  calc
    _ = l1 w (read d.r d.s d.p V) (read d.r d.s d.p A) :=
      congrArg (fun T => l1 w T (read d.r d.s d.p A)) d.eq
    _ = _ := read_l1 d.r d.s d.unit w V A

theorem Reads.mse_eq (d : Reads U V) (w : Matrix I J ℝ) (A : Matrix K L ℝ) :
    mse w U (read d.r d.s d.p A) = mse (push d.r d.s w) V A := by
  calc
    _ = mse w (read d.r d.s d.p V) (read d.r d.s d.p A) :=
      congrArg (fun T => mse w T (read d.r d.s d.p A)) d.eq
    _ = _ := read_mse d.r d.s d.unit w V A
end QGCT.Contrast
