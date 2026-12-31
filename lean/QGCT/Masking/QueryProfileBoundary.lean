module

public import QGCT.Masking.QueryProfileHigh

/-!
# A simultaneous arithmetic and physical threshold

When all individual moment powers in the tail fail their precision
condition, arbitrary support-limited coherent experiments can still
suffice. The boundary depends only on the first positive power.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

open Mixed (once)

variable {P : Prop} {L z : ℝ}

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H) {T : ℕ → ℕ}

def combinedTail (k : ℕ) (D T Q : ℕ → ℕ) (b L z : ℝ) :=
  pair (Mixed.places h s u (Dense.places H k D) b) (experiments k T Q b L z)

theorem tail_exponential (ha : 0 < α) (hl : α ≤ 1) (hd : PolynomiallyBounded D)
    (ht : Short T) (hq : Sparsify.Geometric Q a) (hp : 1 ≤ a) (hb : 2 ≤ b)
    (he : a*b^2 < rate α k) (hL : 2 ≤ L) (hz : 1 ≤ z) (r : ℕ) :
    Everywhere α r (combinedTail h s u k D T Q b L z) := by
  have hh := high_places h s u ha hl hd hb ((le_mul_of_one_le_left (sq_nonneg b) hp).trans_lt he)
  have hu := hh.union (high_experiments ha hl ht hq hp hb he hL hz)
  rw [empty_union] at hu
  exact hu.empty ha hl r

theorem power_interval (ha : 0 < α) (hb : 0 ≤ b) (hk : 0 < k) (T : ℕ → ℕ) :
    Mixed.admitted (Mixed.doubled (powers k T)) (adjust α b) =
      Magnitude.interval (fun n => 2*T n) (fun _ => rate α k ≤ b^2) := by
  ext n d
  constructor
  · rintro ⟨c,⟨t,hn,ht,hc⟩,_,hu⟩
    refine ⟨hn.trans (Nat.mul_le_mul_left _ ht),?_⟩
    exact (pow_le_pow_right₀ (Real.one_le_rpow (by norm_num : (1:ℝ)≤2) ha.le)
      (Nat.succ_le_succ hc)).trans ((admitted_iff ha hb).mp hu)
  intro hh
  exact ⟨k,⟨T n,hh.1,le_rfl,le_rfl⟩,hk,(admitted_iff ha hb).mpr hh.2⟩

theorem tail_profile (ha : 0 < α) (hl : α ≤ 1) (hk : 0 < k) (hd : PolynomiallyBounded D)
    (ht : Short T) (hq : Sparsify.Geometric Q a) (hp : 1 ≤ a) (hb : 2 ≤ b)
    (he : b^2 < rate α k) (hL : 2 ≤ L) (hz : 1 ≤ z) :
    Profile α (Magnitude.interval (fun n => 2*T n) (fun _ => rate α k ≤ a*b^2))
      (combinedTail h s u k D T Q b L z) := by
  have h₀ := high_places h s u ha hl hd hb he
  have h₁ := Profile.transcripts ha hl hb (powers_small ht k _) (Mixed.adaptive_probes _ b)
  have h₂ := Profile.physical ha hl hb (powers_small ht k _) hL hz
  have h₃ := Profile.supported ha hl hq hp hb (powers_small ht k _)
  have hu : ∀ n d, ∀ c ∈ Mixed.doubled (powers k T) n d, k ≤ c := by
    rintro _ _ _ ⟨_,_,_,hm⟩
    exact hm
  have hv : ∀ n d, ∀ c ∈ Mixed.down (powers k T) n d, k ≤ c := by
    rintro _ _ _ ⟨_,_,_,hm⟩
    exact hm
  have hw := h₀.union (h₁.union (h₂.union h₃))
  have hu' (U : ℕ → Set ℕ) : Joint.union (fun _ => ∅) U = U := by ext; simp [Joint.union]
  rw [no_orders ha (by positivity) he hv,no_orders ha (by positivity) he hu,
    power_interval ha (by positivity) hk,mul_pow,Real.sq_sqrt (by positivity),
    hu',hu',hu'] at hw
  exact hw

theorem tail_tradeoff (ha : 0 < α) (hl : α ≤ 1) (hk : 0 < k) (hd : PolynomiallyBounded D)
    (ht : Short T) (hq : Sparsify.Geometric Q a) (hp : 1 ≤ a) (hb : 2 ≤ b)
    (he : b^2 < rate α k) (hL : 2 ≤ L) (hz : 1 ≤ z)
    (hA : Base A) (he' : BelowFull A) (r : ℕ) :
    Classification α A r (combinedTail h s u k D T Q b L z)
      (rate α k ≤ a*b^2 ∧ Coverage A T) := by
  have hw := tail_profile h s u ha hl hk hd ht hq hp hb he hL hz
  apply (hw.classify ha hl hA r).iff
  by_cases h : rate α k ≤ a*b^2
  · rw [← Coverage.double]
    simpa only [h,true_and] using interval_coverage (D := fun n => 2*T n) hA
  have hv : Magnitude.interval (fun n => 2*T n) (fun _ => rate α k ≤ a*b^2) = fun _ => ∅ := by
    ext n t
    simp [Magnitude.interval,h]
  rw [hv,load_empty]
  exact iff_of_false he' (fun hh => h hh.1)

end Coherent.Quotients.Fusion

end QGCT.Masking
