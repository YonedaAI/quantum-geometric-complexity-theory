module

public import QGCT.Cycles.Encoding

/-!
# A row-only inverse must sometimes pay almost a quadratic number of gates

The functions are monotone on 3n inputs. The row count is linear in n,
and the full marking data may contain quadratically many bits. The bound
concerns ordinary shared Boolean circuits, with no monotonicity condition
on those circuits.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Rectangles

open Marking Closure
variable {I : Type*}

open Cslib
variable {n m s : ℕ}

theorem small_tables (n m s : ℕ) :
    #{A : Data n m | Moments.Small s (table A)} ≤
      2^Moments.circuitBits (Arity n m) s := by
  let F := univ.filter fun A : Data n m => Moments.Small s (table A)
  let f : F → {g : BooleanFunction (Arity n m) // Moments.Small s g} :=
    fun A => ⟨table A.val,(mem_filter.mp A.property).2⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (table_injective (congrArg Subtype.val h))
  have h := (Fintype.card_le_of_injective _ hf).trans (Moments.small_card _ _)
  rw [Fintype.card_coe] at h
  exact h

universe u

theorem inverse_obstruction (hn : 13≤n) :
    ∃ f : BooleanFunction (Arity n n),
      (∀ x y, (∀ i, x i=true → y i=true) → f x=true → f y=true) ∧
      f (fun _ => false)=false ∧
      n*n < 12*(Nat.clog 2 (n+1)+1)*Moments.size f ∧
      ∃ r b, n+2≤r ∧ r≤60*n+28 ∧ n≤2*b ∧ b≤r ∧
        ∃ E : Form (Wires (Fin n) (Fin n)) (Fin r),
          ∀ (K : Type u) [Field K] (x : BitString (Arity n n)),
            IsLeast (ranks K E.pool (visible x)) (b + if f x then 1 else 0) := by
  obtain ⟨A,ha⟩ := quadratic_table hn
  obtain ⟨r,b,hr,hl,hbr,hb,E,he⟩ := table_price.{u} A (by omega)
  refine ⟨table A,table_monotone A,?_,ha,r,b,hl,hr,hb,hbr,E,he⟩
  have hv : visible (n:=n) (m:=n) (fun _ => false)=∅ := by ext;simp [visible]
  simp [table,hv,Family.empty]

end Rectangles

end Switching

end QGCT.Cycles
