module

public import QGCT.Consistency.Pressure

/-!
# Restricting the fair-coin coupling to good suffixes

Every selected column may use all rows. The same table coupling
works at a fixed cut because the selection is independent of the
randomness.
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

variable {Y : Finset (BitString d)} {h a T S : ℕ} {Q : Type}
  {P : MultiTapePTM k Bool Q}

variable [Finite Q] (H : Bounds P d p q T S) (r : Mark p q)
include H

theorem table (σ : Coins.Table T) (hj : 0 < j) (hy : 2^(j+2*a) ≤ Y.card) :
    ∑ z ∈ cells Y, (j : ℝ) * (credit P p q z (trial P r σ z) - 1 / 2^a) ≤
      ∑ z ∈ cells Y, (Coins.charge P S r z (trial P r σ z) : ℝ) := by
  let _ := Fintype.ofFinite Q
  have hb : 0 < costBits k Q T S := by
    have hs : 0 < Nat.size (3*(Nat.card Q+1)) := Nat.size_pos.mpr (by omega)
    unfold costBits snapshotBitBudget
    omega
  simp only [← H.gain r σ]
  refine pressure (H.records r σ) (card_canonicalSnapshot_lt_two_pow _ _ _) hb hj hy
    (fun z => Coins.charge P S r z (trial P r σ z)) ?_
  intro z hz
  change costBits k Q T S * (Coins.pack _ (transcript P r z (trial P r σ z))).length ≤ _
  rw [pack_length (H.fits r z _ hz)]
  exact le_rfl

theorem ordinary (hj : 0 < j) (hy : 2^(j+2*a) ≤ Y.card) :
    ∑ z ∈ cells Y, ∑ u : BitString T, (j : ℝ) * (credit P p q z u - 1 / 2^a) ≤
      ∑ z ∈ cells Y, ∑ u : BitString T, (Coins.charge P S r z u : ℝ) := by
  have hs := integrate P (fun z : ↥(cells Y) => input p q z.val) (Parity.cut d r)
    (T := T) (fun z u => (j:ℝ)*(credit P p q z.val u - 1/2^a))
    (fun z u => Coins.charge P S r z.val u) (fun σ => by
      have ht := table H r σ hj hy
      rw [← sum_coe_sort (cells Y),← sum_coe_sort (cells Y)] at ht
      exact ht)
  rw [← sum_coe_sort (cells Y),← sum_coe_sort (cells Y)]
  exact hs


end Panel

end QGCT.Consistency
