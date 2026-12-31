module

public import QGCT.Masking.QueryVectorPlace

/-!
# Shared gate and price thresholds from one finite-field place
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

theorem Mode.screened_iff (π : Mode) (hA : Base A) (hα : 0<α) (hl : α<1) (hv : 1<v)
    (hb : (2:ℝ)^α≤b) (hc : Coverage A D) (hd : ∀ᶠ n in atTop, 2*D n≤n+1) :
    π.Screened A W α k v b D ↔ Criterion A W k v b := by
  refine ⟨fun he => ?_,π.screened hA hα hl hv hb hc hd⟩
  have hs : (1:ℝ)*1<2^α := by simpa using Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hα
  exact (π.classification hA W hα hl hv hb zero_lt_one zero_lt_one hs).mp
    (he.retained hv hd 1 1)

def Mode.LocalTest (π : Mode) (A W : ℕ → ℕ) (α : ℝ) (k : ℕ) (v b : ℝ) (D : ℕ → ℕ) :=
  ∀ F G : Sequences W, (∀ᶠ n in atTop, Promised (width α n) (G n) ∧
    AtPlace h s t P k v b D (F n) (G n)) → (π.Small A F ↔ π.Small A G)

theorem Mode.local_iff (π : Mode) (ho : Magnitude.active H P) (hi : Nat.gcd H.index (degree P)=1)
    (hA : Base A) (hα : 0<α) (hl : α<1) (hv : 1<v)
    (hb : (2:ℝ)^α≤b) (hc : Coverage A D) (hd : ∀ᶠ n in atTop, 2*D n≤n+1) :
    π.LocalTest h s t P A W α k v b D ↔ Criterion A W k v b := by
  simp only [Mode.LocalTest,atPlace_iff h s t P ho hi]
  exact π.screened_iff hA hα hl hv hb hc hd

theorem calls_length : ∀ᶠ n in atTop, 2*calls n≤n+1 := by
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hp : 2 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn
  exact (Nat.mul_le_mul_right (calls n) hp).trans
    ((Nat.mul_div_le ..).trans (Nat.le_succ n))

theorem Mode.rational (π : Mode) (hP : degree P = 1) (hw : ∃ᶠ n in atTop, 0<W n)
    (hα : 0<α) (hl : α<1) (hv : 1<v) (hb : (2:ℝ)^α≤b) :
    π.LocalTest h s t P id W α k v b calls ↔ 2≤v*b ∨ 4≤k := by
  have ho : Magnitude.active H P := by simp [Magnitude.active,hP]
  have hi : Nat.gcd H.index (degree P)=1 := by simp [hP]
  have hs : (1:ℝ)*1<2^α := by simpa using Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hα
  have hA : Base id := Eventually.of_forall fun _ => le_rfl
  exact (π.local_iff h s t P ho hi hA hα hl hv hb calls_coverage calls_length).trans
    ((π.classification hA W hα hl hv hb zero_lt_one zero_lt_one hs).symm.trans
      (π.polynomial hw hα hl hv hb zero_lt_one zero_lt_one hs))

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
