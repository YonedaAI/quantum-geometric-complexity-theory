module

public import QGCT.Masking.ScalarFamily

/-!
# Asymptotic resources of scalar response collections

The number of distinct positions in a query can be much smaller than
the list length when a position is repeated. Both bounds are retained
in the construction, with the length costing at most a factor of 4t.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter

namespace Positions.Scalar

abbrev Menus := (n : ℕ) → Collection n

def Counted (a : ℕ → ℕ) (Q : Menus) : Prop :=
  ∃ A : ℕ, ∀ᶠ n in atTop, (Q n).card ≤ 2^(A*(a n+n))

def Capped (h : ℕ → ℕ) (Q : Menus) : Prop :=
  ∀ᶠ n in atTop, ∀ q ∈ Q n, (support q).card ≤ 2^(n-h n)

def LengthCap (h : ℕ → ℕ) (Q : Menus) : Prop :=
  ∀ᶠ n in atTop, ∀ q ∈ Q n, q.1 ≤ 2^(n-h n)

def PreservesSize (t : ℕ → ℕ) (Q : Menus) : Prop :=
  ∀ f g : Tables, (∀ᶠ n in atTop, Same (Q n) (t n) (f n) (g n)) →
    (PolynomiallyBounded (fun n => size (f n)) ↔ PolynomiallyBounded (fun n => size (g n)))

def PreservesPrice (t : ℕ → ℕ) (Q : Menus) : Prop :=
  ∀ f g : Tables, (∀ᶠ n in atTop, Same (Q n) (t n) (f n) (g n)) →
    (PolynomiallyBounded (fun n => batchSize (f n)) ↔
      PolynomiallyBounded (fun n => batchSize (g n)))

def Reconstruction (t : ℕ → ℕ) (Q : Menus) : Prop :=
  ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧ ∀ᶠ n in atTop, Reconstructs (B n) (t n) (Q n)

variable {a h t : ℕ → ℕ} {Q : Menus} {P : Pools}

theorem LengthCap.capped (hh : LengthCap h Q) : Capped h Q := by
  filter_upwards [hh] with n hn
  exact fun q hq => (support_length q).trans (hn _ hq)

theorem within_pools (ha : Counted a Q) (hc : Capped h Q) :
    Within a h (fun n => pools (Q n)) := by
  obtain ⟨A,hA⟩ := ha
  refine ⟨⟨A,hA.mono fun _ hn => card_image_le.trans hn⟩,?_⟩
  filter_upwards [hc] with n hn
  intro U hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
  exact hn q hq

theorem PreservesSize.tensor (hs : PreservesSize t Q) :
    TensorSize t (fun n => pools (Q n)) :=
  fun f g hm => hs f g (hm.mono fun _ hn => same_of_measured hn)

theorem PreservesPrice.tensor (hs : PreservesPrice t Q) :
    TensorPrice t (fun n => pools (Q n)) :=
  fun f g hm => hs f g (hm.mono fun _ hn => same_of_measured hn)

theorem Same.symm {n t : ℕ} {Q : Collection n} {f g : BooleanFunction n}
    (h : Same Q t f g) : Same Q t g f := fun q hq => (h q hq).symm

theorem Reconstruction.size (hr : Reconstruction t Q) : PreservesSize t Q := by
  obtain ⟨B,hB,he⟩ := hr
  intro f g hm
  constructor
  · intro hf
    apply (reconstruction_poly hf hB).mono
    filter_upwards [he,hm] with n hn hp
    exact hn.size_le hp.symm
  intro hg
  apply (reconstruction_poly hg hB).mono
  filter_upwards [he,hm] with n hn hp
  exact hn.size_le hp

theorem Reconstruction.price (hr : Reconstruction t Q) : PreservesPrice t Q := by
  obtain ⟨B,hB,he⟩ := hr
  intro f g hm
  constructor
  · intro hf
    apply (reconstruction_poly hf hB).mono
    filter_upwards [he,hm] with n hn hp
    exact hn.price_le hp.symm
  intro hg
  apply (reconstruction_poly hg hB).mono
  filter_upwards [he,hm] with n hn hp
  exact hn.price_le hp

theorem draws_le {n : ℕ} (hn : 1 ≤ n) : draws n ≤ 2^(3*n) := by
  have hp : 0 < 2^n := by positivity
  exact (show draws n ≤ 2^(n+2) by unfold draws; rw [pow_add]; norm_num; omega).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem select (hw : Within a h P) (t : ℕ → ℕ) :
    ∃ Q : Menus, Counted a Q ∧ Capped h Q ∧
      (∀ᶠ n in atTop, ∀ q ∈ Q n, q.1 ≤ 4*t n*2^(n-h n)) ∧
      ∀ n f g, Same (Q n) (t n) f g ↔ Measured (P n) (t n) f g := by
  obtain ⟨⟨A,hA⟩,hc⟩ := hw
  choose Q hq hs he using fun n => scalarize (P n) (t n)
  refine ⟨Q,⟨A+3,?_⟩,?_,?_,he⟩
  · filter_upwards [hA,eventually_ge_atTop 1] with n hn h1
    apply ((hq n).trans (Nat.mul_le_mul hn (draws_le h1))).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  · filter_upwards [hc] with n hn
    intro q hq'
    obtain ⟨U,hu,_,h⟩ := hs n q hq'
    exact (card_le_card h).trans (hn U hu)
  filter_upwards [hc] with n hn
  intro q hq'
  obtain ⟨U,hu,h,_⟩ := hs n q hq'
  exact h.trans (Nat.mul_le_mul_left _ (hn U hu))

end Positions.Scalar

end QGCT.Masking
