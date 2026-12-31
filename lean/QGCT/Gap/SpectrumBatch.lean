module

public import QGCT.Gap.SpectrumEmbed

/-!
# Any additive submonoid with a positive element is an exact batch spectrum

An explicit unit-budget price gives the lower threshold.
Every integer demand reaches that threshold exactly when
the corresponding system has an integer solution.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

open Separate Separate.Chain

namespace Table

variable (D : Table k)

def threshold := D.family.card + Fintype.card (Index k)

theorem payment :
    ∃ p : SubmodPrice (Size k) 1, p.value (outputs D.family) = D.threshold :=
  D.bound.unit_price

theorem lower (N : ℕ) :
    N*D.threshold ≤ batchCost (outputs D.family) N := by
  obtain ⟨p,hp⟩ := D.payment
  simpa only [hp,Nat.mul_one] using price_le_batch p Nat.one_pos (outputs D.family) N

theorem batch_iff (N : ℕ) :
    batchCost (outputs D.family) N = N*D.threshold ↔ D.system.Accepts N := by
  rw [← exact_iff]
  constructor
  · intro he
    obtain ⟨u,hu,hc⟩ := batch_lower D.family N
    rw [he,threshold,Nat.mul_add] at hc
    exact ⟨u,hu,by omega⟩
  rintro ⟨v,hv⟩
  refine le_antisymm (hv.covers.upper.trans ?_) (D.lower N)
  rw [threshold,Nat.mul_add]
  exact Nat.add_le_add_left hv.budget _

theorem price_iff :
    maximumPrice (outputs D.family) = D.threshold ↔ D.system.Positive := by
  constructor
  · intro he
    obtain ⟨N,hn,h⟩ := exact_batch D.family
    rw [he,← Nat.cast_mul,Nat.cast_inj] at h
    exact ⟨N,hn,(D.batch_iff N).mp h⟩
  rintro ⟨N,hn,h⟩
  obtain ⟨p,hp⟩ := D.payment
  apply le_antisymm
  · have ht := ((bounded_overhead (outputs D.family)).choose_spec N).1
    rw [(D.batch_iff N).mpr h,Nat.cast_mul] at ht
    exact le_of_mul_le_mul_left ht (Nat.cast_pos.mpr hn)
  simpa only [hp,Nat.cast_one,div_one] using price_le_maximum p Nat.one_pos (outputs D.family)

theorem budget (h : D.system.Positive) (hb : 0 < b) : Block.Attains D.family b := by
  obtain ⟨p,hp⟩ := D.payment
  exact Block.unit ⟨p,by rw [(D.price_iff).mpr h,hp,Nat.cast_one,div_one]⟩ hb

theorem efficient (h : D.system.Positive) (N : ℕ) :
    Block.Efficient D.family N ↔ D.system.Accepts N := by
  rw [Block.Efficient,D.price_iff.mpr h,← Nat.cast_mul,Nat.cast_inj,D.batch_iff]

end Table

namespace System

variable [Fintype V] [Fintype E] (A : System V E)

theorem table_positive (h : A.Positive) : A.table.system.Positive := by
  obtain ⟨N,hn,hN⟩ := h
  exact ⟨N,hn,(A.table_iff N).mpr hN⟩

theorem batch (N : ℕ) :
    batchCost (outputs A.table.family) N = N*A.table.threshold ↔ A.Accepts N :=
  (A.table.batch_iff N).trans (A.table_iff N)

theorem ordinary :
    poolCost (outputs A.table.family) = A.table.threshold ↔ A.Accepts 1 := by
  simpa only [batchCost_one,Nat.one_mul] using A.batch 1

theorem strict (h : ¬A.Accepts 1) :
    A.table.threshold < poolCost (outputs A.table.family) := by
  have hl := A.table.lower 1
  rw [batchCost_one,Nat.one_mul] at hl
  exact lt_of_le_of_ne hl fun he => h (A.ordinary.mp he.symm)

end System

theorem batches {S : ℕ → Prop} (h : Law S) :
    ∃ (n : ℕ) (F : Family n) (d : ℕ), maximumPrice (outputs F) = d ∧
      (∀ b, 0 < b → Block.Attains F b) ∧
      ∀ N, Block.Efficient F N ↔ S N := by
  obtain ⟨V,E,iV,iE,A,hA,he⟩ := h.system
  have ht := A.table_positive hA
  exact ⟨_,A.table.family,A.table.threshold,A.table.price_iff.mpr ht,fun _ => A.table.budget ht,
    fun N => (A.table.efficient ht N).trans ((A.table_iff N).trans (he N))⟩

end QGCT.Gap.Cover.Spectrum
