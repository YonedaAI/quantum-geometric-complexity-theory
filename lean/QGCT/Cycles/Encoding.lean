module

public import QGCT.Cycles.Indexed
public import QGCT.Moments.Circuits

/-!
# Encoding a rectangular family as a Boolean function

There are n selectors, n private wires and m column wires. The n by m
incidence matrix is part of the marks. The lower bound concerns the
shared Boolean gate count as a function of row count and input count.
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

abbrev Data (n m : ℕ) := Fin n → Fin m → Bool
abbrev Arity (n m : ℕ) := n+(n+m)

def slots (n m : ℕ) : Wires (Fin n) (Fin m) ≃ Fin (Arity n m) :=
  ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv

def visible (x : BitString (Arity n m)) : Set (Wires (Fin n) (Fin m)) :=
  {a | x (slots n m a)=true}

theorem visible_surjective (n m : ℕ) : Function.Surjective (visible (n:=n) (m:=m)) := by
  intro S
  exact ⟨fun i => decide ((slots n m).symm i∈S),by ext;simp [visible]⟩

def table (A : Data n m) : BooleanFunction (Arity n m) :=
  fun x => decide ((indexed A).accepts (visible x))

theorem table_injective : Function.Injective (table (n:=n) (m:=m)) := by
  intro A B h
  apply indexed_injective
  funext S
  obtain ⟨x,rfl⟩ := visible_surjective _ _ S
  have he := congrFun h x
  exact propext (by simpa [table] using he)

theorem table_monotone (A : Data n m) :
    ∀ x y, (∀ i, x i=true → y i=true) → table A x=true → table A y=true := by
  intro x y h hx
  exact decide_eq_true ((indexed A).monotone
    (show visible x ⊆ visible y from fun a ha => h (slots n m a) ha) (of_decide_eq_true hx))

theorem data_card (n m : ℕ) : Fintype.card (Data n m)=2^(n*m) := by
  rw [mul_comm n m,pow_mul]
  simp [Data]

theorem large_table (h : Moments.circuitBits (Arity n m) s < n*m) :
    ∃ A : Data n m, s < Moments.size (table A) := by
  by_contra! hn
  let f : Data n m → {g : BooleanFunction (Arity n m) // Moments.Small s g} :=
    fun A => ⟨table A,hn A⟩
  have hi : Function.Injective f := fun _ _ he => table_injective (congrArg Subtype.val he)
  have hc := (Fintype.card_le_of_injective f hi).trans (Moments.small_card _ _)
  rw [data_card] at hc
  exact (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1<2) h)) hc

universe u

theorem table_price (A : Data n m) (hn : 1<n) :
    ∃ r b, r≤60*n+28 ∧ n+2≤r ∧ b≤r ∧ n≤2*b ∧
      ∃ E : Form (Wires (Fin n) (Fin m)) (Fin r),
        ∀ (K : Type u) [Field K] (x : BitString (Arity n m)),
          IsLeast (ranks K E.pool (visible x)) (b + if table A x then 1 else 0) := by
  obtain ⟨E,he⟩ := (indexed A).price.{u}
  have hl := indexed_lower (he (ULift.{u} ℚ)) (by simpa using hn)
  rw [Fintype.card_fin,Fintype.card_fin] at hl
  have hr := (indexed A).row_bound
  rw [Fintype.card_fin] at hr
  refine ⟨_,_,hr,by omega,(indexed A).gates.reducedBase_bound,hl.1,E,fun K _ x => ?_⟩
  simpa [table] using he K (visible x)

def cutoff (n : ℕ) := n*n / (12*(Nat.clog 2 (n+1)+1))

theorem cutoff_ok (hn : 13≤n) :
    Moments.circuitBits (Arity n n) (cutoff n) < n*n := by
  let d := Nat.clog 2 (n+1)
  let p := Nat.clog 2 (Arity n n + cutoff n + 1)
  have hd : d≤n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have hs : cutoff n ≤ n*n := Nat.div_le_self _ _
  have hp : p≤3*d := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm 3 d,pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) (n+1)) 3)
    unfold Arity
    nlinarith
  have hh : cutoff n * (12*(d+1)) ≤ n*n := Nat.div_mul_le_self _ _
  change p + (3+p*2)*cutoff n+p < n*n
  nlinarith [Nat.mul_le_mul_right (cutoff n) hp]

theorem quadratic_table (hn : 13≤n) :
    ∃ A : Data n n, n*n < 12*(Nat.clog 2 (n+1)+1)*Moments.size (table A) := by
  obtain ⟨A,ha⟩ := large_table (cutoff_ok hn)
  exact ⟨A,(Nat.div_lt_iff_lt_mul (by positivity : 0<12*(Nat.clog 2 (n+1)+1))).mp ha
    |>.trans_eq (Nat.mul_comm _ _)⟩

end Rectangles

end Switching

end QGCT.Cycles
