module

public import QGCT.Gap.SpectrumPaint

/-!
# Arbitrary additive submonoids as exact integer price spectra

Whenever the system has a solution at one positive scale,
one helper per edge is optimal both as an ordinary program
and for all finite batches. At the same time its attaining
integer gate budgets are exactly the accepted scales.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

namespace Network

variable [Fintype V] [Fintype E] (A : System V E)

theorem size :
    (graph A).size = (graph A).family.card + (6*Fintype.card V + 20*Fintype.card E) :=
  by rw [Separate.Lists.Graph.size,edges]

theorem count :
    (graph A).family.card ≤ 18*Fintype.card V + 60*Fintype.card E := by
  refine (graph A).family_size.trans ?_
  rw [edges]
  omega

theorem threshold (b : ℕ) :
    (∃ p : SubmodPrice (Dim V E) b, (graph A).size*b ≤ p.value (outputs (graph A).family)) ↔
      A.Accepts b :=
  ((graph A).price_coloring b).trans (coloring_iff A b)

theorem price (h : A.Positive) : maximumPrice (outputs (graph A).family) = (graph A).size := by
  obtain ⟨b,hb,ha⟩ := h
  exact (graph A).maximum hb ((coloring_iff A b).mpr ha)

theorem ordinary (h : A.Positive) : poolCost (outputs (graph A).family) = (graph A).size :=
  (graph A).ordinary (price A h)

theorem budget (h : A.Positive) (hb : 0 < b) :
    Block.Attains (graph A).family b ↔ A.Accepts b :=
  ((graph A).budget (price A h) hb).trans (coloring_iff A b)

theorem efficient (h : A.Positive) (N : ℕ) : Block.Efficient (graph A).family N := by
  have ht := (graph A).reserve (price A h) 0 N
  rw [Slices.Cut.reserve_zero] at ht
  rw [Block.Efficient,price A h,ht,Nat.cast_mul]

end Network

theorem budgets {S : ℕ → Prop} (h : Law S) :
    ∃ (n : ℕ) (F : Family n), maximumPrice (outputs F) = poolCost (outputs F) ∧
      (∀ N, Block.Efficient F N) ∧ ∀ b, 0 < b → (Block.Attains F b ↔ S b) := by
  obtain ⟨V,E,iV,iE,A,hA,he⟩ := h.system
  exact ⟨_,(Network.graph A).family,by rw [Network.price A hA,Network.ordinary A hA],
    Network.efficient A hA,fun b hb => (Network.budget A hA hb).trans (he b)⟩

end QGCT.Gap.Cover.Spectrum
