module

public import QGCT.Consistency.Panel

/-!
# Column restrictions for crossing records

Any collection of still-consistent suffixes is a rectangle in the
inner-product test. Restricting a record partition to these columns
preserves its mixing property. The discrepancy bound depends on the
number of retained columns.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Catalog.Split.Parity

namespace Panel

variable {u v : BitString d}

open Coins

variable {Y : Finset (BitString d)} {α : Type} {h a : ℕ}

def cells (Y : Finset (BitString d)) : Finset (Point d) :=
  univ.filter fun z => z.2 ∈ Y

def volume (Y : Finset (BitString d)) : ℝ := (cells Y).card

theorem mem_cells {z : Point d} : z ∈ cells Y ↔ z.2 ∈ Y := by simp [cells]

theorem cells_eq (Y : Finset (BitString d)) :
    cells Y = (univ : Finset (BitString d)) ×ˢ Y := by ext; simp [cells]

theorem cells_card (Y : Finset (BitString d)) : (cells Y).card = 2^d * Y.card := by
  rw [cells_eq,card_product,card_univ,BitString.card]

theorem volume_eq (Y : Finset (BitString d)) : volume Y = 2^d * (Y.card:ℝ) := by
  rw [volume,cells_card]; push_cast; rfl

theorem volume_pos (hy : 2^h ≤ Y.card) : 0 < volume Y := by
  have hp := (Nat.two_pow_pos _).trans_le hy
  rw [volume_eq]
  positivity

def restrict (Y : Finset (BitString d)) (H : Records d α) : Records d α where
  label := H.label
  valid z := H.valid z ∧ z ∈ cells Y
  mix := by
    intro x y hx hy he
    have h := H.mix hx.1 hy.1 he
    exact ⟨⟨h.1,mem_cells.mpr ((mem_cells (z := y)).mp hy.2)⟩,h.2⟩

theorem estimate {A : Finset (Point d)} {f : Point d → ℝ}
    (hy : 2^(j+2*a) ≤ Y.card) (hs : A ⊆ cells Y)
    (hb : (∑ z ∈ A, f z)^2 ≤ 2^j * ((A.card : ℝ) * 2^d)) :
    (∑ z ∈ A, f z) ≤ volume Y / 2^a := by
  have hv := volume_pos hy
  have hc : (A.card : ℝ) ≤ volume Y := Nat.cast_le.mpr (card_le_card hs)
  have hu : (2:ℝ)^(j+2*a) ≤ Y.card := by exact_mod_cast hy
  apply le_of_sq_le_sq _ (by positivity)
  refine hb.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)).trans ?_)
  rw [div_pow,le_div_iff₀ (by positivity)]
  calc
    _ = 2^(j+2*a)*(volume Y * 2^d) := by
      rw [pow_add,mul_comm 2 a,pow_mul]; ring
    _ ≤ (Y.card : ℝ) * (volume Y * 2^d) :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by rw [volume_eq]; ring


end Panel

end QGCT.Consistency
