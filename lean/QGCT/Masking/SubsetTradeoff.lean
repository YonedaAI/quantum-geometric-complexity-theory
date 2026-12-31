module

public import QGCT.Masking.SubsetMenu

/-!
# Sharp position budgets for unweighted subsets

The count 2^O(a+n) absorbs the subset-selection factor whenever
t = O(a+n). This includes the canonical half-order. A single
unweighted response is measured on each fixed subset.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics

namespace Positions.Scalar

def SubsetReconstruction (t : ℕ → ℕ) (P : Pools) : Prop :=
  ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧ ∀ᶠ n in atTop, SubsetReconstructs (B n) (t n) (P n)

def SubsetSize (t : ℕ → ℕ) (P : Pools) : Prop :=
  ∀ f g : Tables, (∀ᶠ n in atTop, SubsetSame (P n) (t n) (f n) (g n)) →
    (PolynomiallyBounded (fun n => size (f n)) ↔ PolynomiallyBounded (fun n => size (g n)))

def SubsetPrice (t : ℕ → ℕ) (P : Pools) : Prop :=
  ∀ f g : Tables, (∀ᶠ n in atTop, SubsetSame (P n) (t n) (f n) (g n)) →
    (PolynomiallyBounded (fun n => batchSize (f n)) ↔
      PolynomiallyBounded (fun n => batchSize (g n)))

variable {a h t : ℕ → ℕ} {P : Pools}

theorem SubsetSize.tensor (hs : SubsetSize t P) : TensorSize t P :=
  fun f g hm => hs f g (hm.mono fun _ hn => measured_subset hn)

theorem SubsetPrice.tensor (hs : SubsetPrice t P) : TensorPrice t P :=
  fun f g hm => hs f g (hm.mono fun _ hn => measured_subset hn)

theorem SubsetReconstruction.tensor (hr : SubsetReconstruction t P) : TensorReconstruction t P := by
  obtain ⟨B,hB,he⟩ := hr
  exact ⟨B,hB,he.mono fun _ hn => hn.tensor⟩

theorem subset_reconstruction_iff (h : ℕ → ℕ) (ht : LinearOrder a t) :
    (∃ P, Within a h P ∧ SubsetReconstruction t P) ↔ Required a h ∧ Scale t := by
  rw [← tensor_reconstruction_iff]
  constructor
  · rintro ⟨P,hw,hr⟩
    exact ⟨P,hw,hr.tensor⟩
  rintro ⟨P,hw,B,hB,hr⟩
  obtain ⟨Q,hq,he⟩ := subset_select hw ht
  refine ⟨Q,hq,B,hB,?_⟩
  filter_upwards [hr] with n hn
  exact fun f g hm => hn f g ((he n f g).mp hm)

theorem subset_preservation_iff (h : ℕ → ℕ) (ht : LinearOrder a t) :
    (∃ P, Within a h P ∧ (SubsetSize t P ∨ SubsetPrice t P)) ↔ Required a h ∧ Scale t := by
  constructor
  · rintro ⟨P,hw,hs⟩
    exact tensor_necessary hw (hs.imp SubsetSize.tensor SubsetPrice.tensor)
  intro hh
  obtain ⟨P,hw,hr⟩ := (tensor_reconstruction_iff _ _ _).mpr hh
  obtain ⟨Q,hq,he⟩ := subset_select hw ht
  exact ⟨Q,hq,Or.inl fun f g hm => hr.size f g (hm.mono fun n hn => (he n (f n) (g n)).mp hn)⟩

theorem subset_tradeoff (h : ℕ → ℕ) (ht : LinearOrder a t) :
    (∃ P, Within a h P ∧ SubsetSize t P ∧ SubsetPrice t P) ↔
      (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => (t n:ℝ)) ∧
      (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => ((2^(n-h n) : ℕ):ℝ)) ∧
      ∃ C : ℕ, ∀ᶠ n in atTop, h n ^ 2 ≤ C * (a n + n) * (Nat.log 2 n+1) := by
  rw [← tensor_tradeoff]
  constructor
  · rintro ⟨P,hw,hs,hp⟩
    exact ⟨P,hw,hs.tensor,hp.tensor⟩
  rintro ⟨P,hw,hs,hp⟩
  obtain ⟨Q,hq,he⟩ := subset_select hw ht
  exact ⟨Q,hq,fun f g hm => hs f g (hm.mono fun n hn => (he n (f n) (g n)).mp hn),
    fun f g hm => hp f g (hm.mono fun n hn => (he n (f n) (g n)).mp hn)⟩

theorem subset_half_order_iff (h : ℕ → ℕ) :
    (∃ P : Pools, Exponential h P ∧
      ∀ᶠ n in atTop, SubsetReconstructs (n+2) (halfOrder n) (P n)) ↔ Fits h := by
  rw [← Positions.half_order_iff]
  constructor
  · rintro ⟨P,hw,hr⟩
    exact ⟨P,hw,hr.mono fun _ hn => hn.tensor⟩
  rintro ⟨P,hw,hr⟩
  have hp : Within (fun _ => 0) h P := by simpa [Within,Exponential] using hw
  obtain ⟨Q,hq,he⟩ := subset_select hp (linear_half_order _)
  refine ⟨Q,by simpa [Within,Exponential] using hq,?_⟩
  filter_upwards [hr] with n hn
  exact fun f g hm => hn f g ((he n f g).mp hm)

end Positions.Scalar

end QGCT.Masking
