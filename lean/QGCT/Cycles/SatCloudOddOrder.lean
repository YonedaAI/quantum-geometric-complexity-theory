module

public import QGCT.Cycles.SatCloudOddEnd

/-!
# Odd terminal counts force high algebraic order in characteristic zero and two

The highest mixed coefficient is an odd integer times the label
difference. The conclusion therefore holds for any two labels whose
difference is annihilated by no odd integer.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Census

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def top : ℕ → (Word → A) → A
  | 0,g => g []
  | n+1,g => top n (difference g)

theorem top_hom (h : A →+ B) (n : ℕ) (g : Word → A) :
    h (top n g) = top n (h ∘ g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [top,top,ih]
    exact congrArg (top n) (funext fun x => map_sub h _ _)

theorem top_add (n : ℕ) (g h : Word → A) :
    top n (fun x => g x + h x) = top n g + top n h := by
  induction n generalizing g h with
  | zero => rfl
  | succ n ih =>
    rw [top,top,top,← ih]
    exact congrArg (top n) (funext fun _ => by simp only [difference,sub_eq_add_neg,neg_add_rev];ac_rfl)

theorem top_zero (n : ℕ) : top n (fun _ => (0 : A)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [top,show difference (fun _ => (0 : A)) = _ from funext fun _ =>
      sub_self (0 : A),ih]

theorem top_constant (n : ℕ) (a : A) : top (n+1) (fun _ => a) = 0 := by
  rw [top,show difference (fun _ => a) = _ from funext fun _ => sub_self a,top_zero]

theorem top_bool (n : ℕ) (g : Word → Bool) : top n g = total n g := by
  induction n generalizing g with
  | zero => exact (total_zero _).symm
  | succ n ih =>
    rw [top,ih,total_cons,← total_add]
    exact congrArg (total n) (funext fun x => by
      unfold difference
      cases g (true::x) <;> cases g (false::x) <;> rfl)

def counts (g : Word → Bool) := fun x => if g x then (1 : ℤ) else 0

theorem top_odd {g : Word → Bool} (h : total n g = 1) :
    ((top n (counts g) : ℤ) : Bool) = 1 := by
  have he : (Int.castRingHom Bool).toAddMonoidHom ∘ counts g = g := by
    funext x
    cases hx : g x <;> simp [counts,hx] <;> rfl
  exact (top_hom (Int.castRingHom Bool).toAddMonoidHom _ _).trans
    ((congrArg (top n) he).trans ((top_bool n g).trans h))

theorem top_embed (g : Word → Bool) (φ : Bool → A) (hn : 1 ≤ n) :
    top n (φ ∘ g) = top n (counts g) • (φ true - φ false) := by
  let h : ℤ →+ A := AddMonoidHom.mk' (fun z : ℤ => z • (φ true - φ false))
    (fun _ _ => add_smul _ _ _)
  have he : φ ∘ g = fun x => (h ∘ counts g) x + φ false := by
    funext x
    change φ (g x) = counts g x • (φ true - φ false) + φ false
    cases hx : g x <;> simp [counts,hx]
  cases n with
  | zero => omega
  | succ n =>
    rw [he,top_add,top_constant,add_zero,← top_hom h]
    rfl

def OddFaithful (φ : Bool → A) :=
  ∀ z : ℤ, (z : Bool) = 1 → z • (φ true - φ false) ≠ 0

theorem odd_bool : OddFaithful (id : Bool → Bool) := by
  intro z hz
  rw [id_eq,id_eq,zsmul_eq_mul,hz]
  decide

theorem odd_charZero {K : Type*} [Ring K] [CharZero K] [NoZeroDivisors K]
    {φ : Bool → K} (h : Function.Injective φ) : OddFaithful φ := by
  intro z hz
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  rw [zsmul_eq_mul]
  exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (sub_ne_zero.mpr (h.ne (by decide)))

theorem low_top {g : Word → A} (h : Low n k g) (hk : k < n) : top n g = 0 := by
  induction n generalizing g k with
  | zero => omega
  | succ n ih =>
    rw [top]
    by_cases hd : k = 0
    · subst k
      have he : top n (difference g) = top n (fun _ => 0) := by
        have ht : Low n 0 (difference g) := h.diff
        by_cases hn : n = 0
        · subst n
          exact sub_eq_zero.mpr (h.zero_order rfl rfl)
        rw [ih ht (by omega),top_zero]
      exact he.trans (top_zero _)
    exact ih h.diff (by omega)

theorem low_tail {g : Word → A} (h : Low n k g) {P : Word} (he : P.length+m = n) :
    Low m k (fun x => g (P ++ x)) := by
  induction P generalizing g n with
  | nil =>
    rw [List.length_nil,zero_add] at he
    subst n
    exact h
  | cons a P ih =>
    have h₁ : P.length+m+1 = n := by rw [List.length_cons] at he;omega
    rw [← h₁] at h
    exact ih (h.restrict a) rfl

theorem OddEnd.order {φ : Bool → A} (h : OddEnd f n m) (hf : OddFaithful φ)
    (hl : Low n k (φ ∘ f)) : m ≤ k := by
  obtain ⟨P,hP,h⟩ := h
  by_contra! he
  have hz := low_top (low_tail hl hP) he
  change top m (φ ∘ fun x => f (P ++ x)) = 0 at hz
  rw [top_embed _ _ (by omega)] at hz
  exact hf _ (top_odd h) hz

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
