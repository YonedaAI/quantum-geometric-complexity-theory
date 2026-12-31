module

public import QGCT.Masking.TensorMenuExact
public import QGCT.Masking.PositionExponential
public import QGCT.Masking.EvenTransfer

/-!
# Polynomial transfer from one restricted tensor

The order and the two parameters for position pools are arbitrary
functions of the width. Eventual tensor equality suffices for both
circuit size and maximum submodular price.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter Asymptotics

namespace Positions

variable {n k : ℕ} {F : Family n} {f g : BooleanFunction n}

theorem measured_of_even (h : EvenAgreement f g k) : Measured F k f g :=
  fun _ _ xs _ => h xs

variable {a h t : ℕ → ℕ} {P : Pools}

def TensorSize (t : ℕ → ℕ) (P : Pools) : Prop :=
  ∀ f g : Tables, (∀ᶠ n in atTop, Measured (P n) (t n) (f n) (g n)) →
    (PolynomiallyBounded (fun n => size (f n)) ↔ PolynomiallyBounded (fun n => size (g n)))

def TensorPrice (t : ℕ → ℕ) (P : Pools) : Prop :=
  ∀ f g : Tables, (∀ᶠ n in atTop, Measured (P n) (t n) (f n) (g n)) →
    (PolynomiallyBounded (fun n => batchSize (f n)) ↔
      PolynomiallyBounded (fun n => batchSize (g n)))

def TensorReconstruction (t : ℕ → ℕ) (P : Pools) : Prop :=
  ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧ ∀ᶠ n in atTop, TensorReconstructs (B n) (t n) (P n)

theorem TensorReconstruction.size (hr : TensorReconstruction t P) : TensorSize t P := by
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

theorem TensorReconstruction.price (hr : TensorReconstruction t P) : TensorPrice t P := by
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

theorem TensorSize.scale (hs : TensorSize t P) : Scale t := by
  rw [scale_iff_bigO,← even_size_transfer_iff]
  exact fun f g hm => hs f g (Eventually.of_forall fun n => measured_of_even (hm n))

theorem TensorPrice.scale (hs : TensorPrice t P) : Scale t := by
  rw [scale_iff_bigO,← even_price_transfer_iff]
  exact fun f g hm => hs f g (Eventually.of_forall fun n => measured_of_even (hm n))

theorem TensorSize.preserves (hs : TensorSize t P) : PreservesSize P :=
  fun f g hm => (hs f g (Eventually.of_forall fun n => (hm n).profiles.measured _)).mpr

theorem TensorPrice.preserves (hs : TensorPrice t P) : PreservesPrice P :=
  fun f g hm => (hs f g (Eventually.of_forall fun n => (hm n).profiles.measured _)).mpr

theorem tensor_necessary (hw : Within a h P) (hp : TensorSize t P ∨ TensorPrice t P) :
    Required a h ∧ Scale t :=
  ⟨Required.of_preservation hw (hp.imp TensorSize.preserves TensorPrice.preserves),
    hp.elim TensorSize.scale TensorPrice.scale⟩

theorem Required.tensor (hr : Required a h) (ht : Scale t) :
    ∃ P : Pools, Within a h P ∧ TensorReconstruction t P := by
  obtain ⟨hs,C,hc⟩ := hr
  obtain ⟨e,he⟩ := hs.resolves
  obtain ⟨d,hd⟩ := ht.resolves
  let B (n : ℕ) := n+2+n^e+n^d
  have hh : ∀ᶠ n in atTop, ∃ F : Family n, F.card ≤ 2^((4*C+21)*(a n+n)) ∧
      (∀ U ∈ F, U.card ≤ 2^(n-h n)) ∧ TensorReconstructs (B n) (t n) F := by
    filter_upwards [he,hd,hc,eventually_ge_atTop 2] with n hn hm hc h2
    apply exact_tensor_menu h2 (by omega) (by unfold B;omega) hc
    · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans
        (hn.trans (Nat.pow_le_pow_left (by unfold B; omega) _))
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans
      (hm.trans (Nat.pow_le_pow_left (by unfold B; omega) _))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  choose Q hq using hN
  let P : Pools := fun n => if hv : N ≤ n then Q n hv else ∅
  refine ⟨P,⟨⟨4*C+21,?_⟩,?_⟩,B,by unfold B;fun_prop,?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simpa [P,hn] using (hq n hn).1
  · filter_upwards [eventually_ge_atTop N] with n hn
    simpa [P,hn] using (hq n hn).2.1
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa [P,hn] using (hq n hn).2.2

end Positions

end QGCT.Masking
