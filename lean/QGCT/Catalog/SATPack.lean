module

public import QGCT.Catalog.SATCount

/-!
# Recovering a cut point without paying for another snapshot

A transcript over an alphabet of at most two thirds of the full
size leaves room to record an internal cut. For n>0 there are n
positions after a symbol. For n=0 the only cut is at zero.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

namespace Paired

variable {α β : Type*}

theorem slack (n : ℕ) : max 1 n * 2^n ≤ 3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : n < 2
    · interval_cases n <;> decide
    have hn : 2 ≤ n := by omega
    rw [max_eq_right (by omega : 1 ≤ n)] at ih
    rw [max_eq_right (by omega : 1 ≤ n+1),pow_succ,pow_succ]
    calc
      _ = ((n+1)*2)*2^n := by ring
      _ ≤ (n*3)*2^n := Nat.mul_le_mul_right _ (by omega)
      _ = n*2^n*3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

abbrev SplitWord (α : Type*) := Σ n : ℕ, Fin (max 1 n) × (Fin n → α)

def mark (x y : List α) : SplitWord α :=
  ⟨(x++y).length,⟨x.length-1,by rw [List.length_append]; omega⟩,(x++y).get⟩

def unmark (w : SplitWord α) : List α × List α :=
  let j := min w.1 (w.2.1.val+1)
  ((List.ofFn w.2.2).take j,(List.ofFn w.2.2).drop j)

theorem unmark_mark {x y : List α} (h : x.length = 0 → y.length = 0) :
    unmark (mark x y) = (x,y) := by
  have he : min (x++y).length (x.length-1+1) = x.length := by
    rw [List.length_append]; omega
  simp only [unmark,mark,he,List.ofFn_get,List.take_left,List.drop_left]

variable [Fintype α] [Fintype β] (h : 3*Fintype.card α ≤ 2*Fintype.card β)

include h in
theorem capacity (n : ℕ) :
    Fintype.card (Fin (max 1 n) × (Fin n → α)) ≤ Fintype.card (Fin n → β) := by
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
  apply Nat.le_of_mul_le_mul_left _ (by exact Nat.two_pow_pos n)
  calc
    _ = (max 1 n * 2^n) * Fintype.card α ^ n := by ring
    _ ≤ 3^n * Fintype.card α ^ n := Nat.mul_le_mul_right _ (slack n)
    _ = (3*Fintype.card α)^n := (mul_pow _ _ _).symm
    _ ≤ (2*Fintype.card β)^n := Nat.pow_le_pow_left h _
    _ = _ := mul_pow _ _ _

def assign (n : ℕ) : (Fin (max 1 n) × (Fin n → α)) ↪ (Fin n → β) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (capacity h n))

def pack (w : SplitWord α) : List β := List.ofFn (assign h w.1 w.2)

@[simp] theorem pack_length (w : SplitWord α) : (pack h w).length = w.1 :=
  List.length_ofFn

theorem pack_inj : Function.Injective (pack h) := by
  rintro ⟨n,x⟩ ⟨m,y⟩ he
  have hn := congrArg List.length he
  simp only [pack_length] at hn
  subst m
  exact congrArg (Sigma.mk n) ((assign h n).injective (List.ofFn_inj.mp he))

theorem decode {x y u v : List α} (he : pack h (mark x y) = pack h (mark u v))
    (h₁ : x.length = 0 → y.length = 0) (h₂ : u.length = 0 → v.length = 0) :
    x = u ∧ y = v := by
  have hu := congrArg unmark (pack_inj h he)
  rw [unmark_mark h₁,unmark_mark h₂] at hu
  exact Prod.mk.inj hu

end Paired

end QGCT.Catalog.Split
