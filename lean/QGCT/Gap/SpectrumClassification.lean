module

public import QGCT.Gap.SpectrumLaw
public import QGCT.Gap.SpectrumBatch
public import QGCT.Gap.SpectrumBudget

/-!
# Classification of exact batch and price spectra

For arbitrary Boolean output pools the two sets are
nontrivial additive submonoids of the natural numbers.
There are no further joint restrictions. Every prescribed
pair occurs for a set of three-input disjunctions with
integral optimum, even with the reserve size fixed in advance.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

variable {U W : ℕ → Prop} {S : Pool n}

/-- Both exactness sets with the number of reusable auxiliary
pools fixed to any prescribed finite value. -/
structure Realizes (S : Pool n) (U W : ℕ → Prop) : Prop where
  integral : ∃ d : ℕ, maximumPrice S = d
  exact : ∀ R N, ExactAt S R N ↔ U N
  prices : ∀ b, Budgets S b ↔ W b

theorem Realizes.batch (h : Realizes S U W) : BatchSizes S = U := by
  funext N
  exact propext ⟨fun ⟨R,hR⟩ => (h.exact R N).mp hR,fun hN => ⟨0,(h.exact 0 N).mpr hN⟩⟩

theorem Realizes.budget (h : Realizes S U W) : Budgets S = W :=
  funext fun b => propext (h.prices b)

theorem Realizes.laws (h : Realizes S U W) : Law U ∧ Law W := by
  rw [← h.batch,← h.budget]
  exact ⟨batch_law S,price_law S⟩

theorem realize (hu : Law U) (hw : Law W) :
    ∃ (n : ℕ) (F : Family n), Realizes (outputs F) U W := by
  obtain ⟨n,F,d,hp,hb,he⟩ := batches hu
  obtain ⟨m,G,hq,hf,hg⟩ := budgets hw
  refine ⟨n+m,Block.direct F G,⟨d+poolCost (outputs G),?_⟩,?_,?_⟩
  · rw [Block.maximum,hp,hq,Nat.cast_add]
  · intro R N
    rw [ExactAt,Polarity.reserve_original]
    change Block.Efficient (Block.direct F G) N ↔ _
    rw [Block.efficient,and_iff_left (hf N),he]
  intro b
  by_cases hz : b = 0
  · subst b
    exact iff_of_true (price_zero _) hw.zero
  have h : 0 < b := Nat.pos_of_ne_zero hz
  rw [price_iff _ h]
  change Block.Attains (Block.direct F G) b ↔ _
  rw [Block.attains h,and_iff_right (hb b h),hg b h]

theorem triples :
    (∃ (n : ℕ) (F : Family n), Realizes (outputs F) U W) ↔ Law U ∧ Law W :=
  ⟨fun ⟨_,_,h⟩ => h.laws,fun ⟨hu,hw⟩ => realize hu hw⟩

theorem classification :
    (∃ (n : ℕ) (S : Pool n), BatchSizes S = U ∧ Budgets S = W) ↔ Law U ∧ Law W := by
  constructor
  · rintro ⟨n,S,rfl,rfl⟩
    exact ⟨batch_law S,price_law S⟩
  rintro ⟨hu,hw⟩
  obtain ⟨n,F,h⟩ := realize hu hw
  exact ⟨_,outputs F,h.batch,h.budget⟩

theorem transfer (S : Pool n) :
    ∃ (m : ℕ) (F : Family m), Realizes (outputs F) (BatchSizes S) (Budgets S) :=
  realize (batch_law S) (price_law S)

theorem Realizes.shift {T : Pool m} {d : ℕ} (h : Realizes S U W)
    (ht : Slices.Cut.Shift S T d) : Realizes T U W := by
  obtain ⟨a,ha⟩ := h.integral
  refine ⟨⟨a+d,by rw [ht.price,ha,Nat.cast_add]⟩,?_,?_⟩
  · intro R N
    rw [← h.exact R N,ExactAt,ExactAt,ht.reserve,ht.price,Nat.cast_add,Nat.cast_mul,mul_add,
      add_left_inj]
  intro b
  rw [← h.prices b]
  by_cases hb : b = 0
  · subst b
    exact iff_of_true (price_zero _) (price_zero _)
  have hp := Nat.pos_of_ne_zero hb
  rw [price_iff _ hp,price_iff _ hp,ht.budgets hp]

theorem antitone :
    (∃ (n : ℕ) (S : Pool n), Realizes S U W ∧
      ∀ f ∈ S, Antitone f ∧
        ((Slices.Support.support f).card = 1 ∨ (Slices.Support.support f).card = 3)) ↔
      Law U ∧ Law W := by
  refine ⟨fun ⟨_,_,h,_⟩ => h.laws,?_⟩
  rintro ⟨hu,hw⟩
  obtain ⟨n,F,h⟩ := realize hu hw
  exact ⟨_,Polarity.decreasing F,h.shift (Polarity.decreasing_shift F),Polarity.decreasing_members F⟩

end QGCT.Gap.Cover.Spectrum
