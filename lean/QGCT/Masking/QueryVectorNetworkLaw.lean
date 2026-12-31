module

public import QGCT.Masking.QueryVectorReadout

/-!
# The same sharp classification from least network costs or Born probabilities
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix
open scoped PowerSeries.WithPiTopology

variable {I : Type*} {c : ℕ} {F G : BitString n → BitString j}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

    (P : Place K)

open PowerSeries
variable {A W D : ℕ → ℕ} {u a : ℝ}

open QGCT.TensorPricing
variable {X : Type*} [PseudoMetricSpace X] (x y : X)

abbrev Meter := ∀ {n j c : ℕ} {I : Type}, Reader I n j c → ((I → Bool) → Bool) →
  (BitString n → BitString j) → (BitString n → BitString j) → ℝ

def readings (M : Meter) (k : ℕ) (v b : ℝ) (D : ℕ → ℕ)
    (F G : BitString n → BitString j) :=
  (∀ i, ∀ xs : Fin 4 → BitString n,
    M (channel n (shortCopies k v n) i) (parity_at xs) F G ≤ shortTolerance k b n) ∧
  (∀ i, ∀ xs : Fin (4*D n) → BitString n,
    M (channel n 1 i) (parity_at xs) F G ≤ 1/b^n) ∧
  M (occupancy G (sampleSize k v n)) (fun z => z ()) F G ≤ sampleError k b n ∧
  M (occupancy F (sampleSize k v n)) (fun z => z ()) G F ≤ sampleError k b n

def Mode.Test (π : Mode) (M : Meter) (A W : ℕ → ℕ) (α : ℝ) (k : ℕ) (v b : ℝ) (D : ℕ → ℕ) :=
  ∀ F G : Sequences W, (∀ᶠ n in atTop, Promised (width α n) (G n) ∧
    readings M k v b D (F n) (G n)) → (π.Small A F ↔ π.Small A G)

theorem born_readings_field (K₀ : Type*) [Field K₀] [Fintype K₀] (p₀ : ℕ) [Fact p₀.Prime]
    [CharP K₀ p₀] (k : ℕ) (v b : ℝ) (D : ℕ → ℕ) (F G : BitString n → BitString j) :
    readings bornGap k v b D F G ↔ Screen k v b D F G := by
  obtain ⟨Q,hQ⟩ := degree_place_exists K₀ p₀ (by decide : 0<1)
  let H := quadratic_step K₀ p₀ 1
  have h : 2 ∣ Nat.card H := (step_card K₀ p₀ 1).symm ▸ dvd_refl _
  let _ := Fintype.ofFinite (Gal(Extension K₀ p₀ (2*1) / K₀) ⧸ H)
  let s := CosetSection.chosen H
  have ho : Magnitude.active H Q := by simp [Magnitude.active,hQ]
  have hi : Nat.gcd H.index (degree Q)=1 := by simp [hQ]
  have hxy : 0<dist (0:ℝ) 1 := by norm_num
  rw [← atPlace_iff h s s Q ho hi]
  simp only [readings,AtPlace,atOrder,atSupport,distance_network h s s Q 0 1 ho hi hxy,
    network_born 0 1 hxy]

theorem born_readings (k : ℕ) (v b : ℝ) (D : ℕ → ℕ) (F G : BitString n → BitString j) :
    readings bornGap k v b D F G ↔ Screen k v b D F G :=
  born_readings_field (ZMod 2) 2 k v b D F G

theorem Mode.born_iff (π : Mode) (hA : Base A) (hα : 0<α) (hl : α<1) (hv : 1<v)
    (hb : (2:ℝ)^α≤b) (hc : Coverage A D) (hd : ∀ᶠ n in atTop, 2*D n≤n+1) :
    π.Test bornGap A W α k v b D ↔ Criterion A W k v b := by
  simp only [Test,born_readings]
  exact π.screened_iff hA hα hl hv hb hc hd

theorem Mode.network_iff (π : Mode) (hxy : 0<dist x y) (hA : Base A) (hα : 0<α)
    (hl : α<1) (hv : 1<v) (hb : (2:ℝ)^α≤b) (hc : Coverage A D)
    (hd : ∀ᶠ n in atTop, 2*D n≤n+1) :
    π.Test (networkGap x y) A W α k v b D ↔ Criterion A W k v b := by
  rw [← π.born_iff hA hα hl hv hb hc hd]
  simp only [Test,readings,network_born x y hxy]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
