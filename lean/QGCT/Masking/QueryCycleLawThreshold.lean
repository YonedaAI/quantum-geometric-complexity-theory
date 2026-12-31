module

public import QGCT.Masking.QueryCycleLawScale

/-!
# A shared precision cutoff for fixed and adaptive joint measurements

The informative orders now form a downward-closed set. At one
positive cycle count a sublinear observation budget preserves both
polynomial classes exactly at the same exponential precision as the
individual parity coefficients, with the even endpoint qualification.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Mixed

variable {U : Schedule} {j c : ℕ} {b : ℝ} {D : ℕ → ℕ} {T : Magnitude.Tests}

structure Compatible (U : Schedule) (b : ℝ) (T : Magnitude.Tests) : Prop where
  sees : Sees U b T
  tolerates : Tolerates U b T
  capped : high_capped U b

theorem Probes.compatible (ht : Probes U b T) (hb : 0 < b) (hc : PrefixSmall U b) :
    Compatible (down U) b T :=
  ⟨ht.sees,ht.tolerates hb hc,hc.capped⟩

theorem Compatible.classify (ht : Compatible U b T) (hb : 0 < b)
    (he : ∀ n d, ∀ c ∈ U n d, 0 < c → Even c → b^2 ≠ 2^(c+1)) :
    (Magnitude.Preserves T size ↔ Magnitude.Enough (admitted U b)) ∧
    (Magnitude.Preserves T batchSize ↔ Magnitude.Enough (admitted U b)) := by
  have hh : admitted U b = usable U b := by
    ext n d
    apply exists_congr
    intro c
    apply and_congr_right
    intro hu
    apply and_congr_right
    intro hp
    refine ⟨fun h => ?_,fun h => h.elim (fun ht => ht.le) And.right⟩
    rcases Nat.even_or_odd c with ho|ho
    · exact Or.inl (lt_of_le_of_ne h (he n d c hu hp ho).symm)
    exact Or.inr ⟨ho,h⟩
  have hi (hu : Magnitude.Enough (admitted U b)) := ht.sees.sufficient hb (hh ▸ hu)
  exact ⟨⟨fun h => ht.tolerates.necessary hb ht.capped (.inl h),fun h => (hi h).1⟩,
    ⟨fun h => ht.tolerates.necessary hb ht.capped (.inr h),fun h => (hi h).2⟩⟩

theorem Probes.classify (ht : Probes U b T) (hb : 0 < b) (hc : PrefixSmall U b)
    (he : ∀ n d, ∀ c ∈ U n d, 0 < c → Even c → b^2 ≠ 2^(c+1)) :
    (Magnitude.Preserves T size ↔ Magnitude.Enough (admitted (down U) b)) ∧
    (Magnitude.Preserves T batchSize ↔ Magnitude.Enough (admitted (down U) b)) := by
  apply (ht.compatible hb hc).classify hb
  rintro n d c ⟨m,_,hu⟩
  exact he n m c hu

def once (D : ℕ → ℕ) (c : ℕ) : Schedule :=
  fun n d => {i | d = D n ∧ i = c}

theorem admitted_once (hc : 0 < c) (b : ℝ) (D : ℕ → ℕ) :
    admitted (down (once D c)) b = Magnitude.interval D (fun _ => 2^(c+1) ≤ b^2) := by
  ext n d
  constructor
  · rintro ⟨_,⟨_,hd,rfl,rfl⟩,_,he⟩
    exact ⟨hd,he⟩
  exact fun h => ⟨c,⟨D n,h.1,rfl,rfl⟩,hc,h.2⟩

theorem sublinear (hD : (fun n => (D n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ))) :
    ∀ L, ∀ᶠ n in atTop, L * D n ≤ n := by
  intro L
  filter_upwards [hD.bound (show (0:ℝ) < ((L:ℝ)+1)⁻¹ by positivity)] with n hn
  rw [Real.norm_natCast,Real.norm_natCast,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hn
  exact_mod_cast (show (L:ℝ)*D n ≤ n by nlinarith only [hn,Nat.cast_nonneg (α := ℝ) (D n)])

theorem Probes.one (ht : Probes (once D c) b T) (hc : 0 < c) (hb : 0 < b)
    (hD : (fun n => (D n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)))
    (he : Odd c ∨ b^2 ≠ 2^(c+1)) :
    let ok := 2^(c+1) ≤ b^2 ∧
      (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => (D n:ℝ))
    (Magnitude.Preserves T size ↔ ok) ∧ (Magnitude.Preserves T batchSize ↔ ok) := by
  have hp : PrefixSmall (once D c) b :=
    small ⟨D,sublinear hD,Eventually.of_forall fun _ _ _ hu => hu.1.le⟩
  have hh := ht.classify hb hp (by
    rintro n d _ ⟨_,rfl⟩ _ ho
    exact he.resolve_left (Nat.not_odd_iff_even.mpr ho))
  simpa only [admitted_once hc,Magnitude.interval_iff,Filter.eventually_const] using hh

theorem one_fixed (D : ℕ → ℕ) (c : ℕ) (b : ℝ) :
    fixed (once D c) b = (fun n f g => Cycles.Fixed f g c (D n) (1/b^n)) := by
  funext n f g
  exact propext ⟨fun h => h _ _ ⟨rfl,rfl⟩,fun h _ _ he => by obtain ⟨rfl,rfl⟩ := he;exact h⟩

theorem one_adaptive (D : ℕ → ℕ) (c : ℕ) (b : ℝ) :
    adaptive (once D c) b = (fun n f g => Cycles.Adaptive f g c (D n) (1/b^n)) := by
  funext n f g
  exact propext ⟨fun h => h _ _ ⟨rfl,rfl⟩,fun h _ _ he => by obtain ⟨rfl,rfl⟩ := he;exact h⟩

end Coherent.Mixed

end QGCT.Masking
