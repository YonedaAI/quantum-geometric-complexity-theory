module

public import QGCT.Masking.QueryCycleEndpoint

/-!
# One sharp criterion for arithmetic, classical and physical schedules

An available exponent is retained when b² ≥ 2^(c+1), including
equality for even c. Only the discarded orders require an upper
envelope, and only the converse uses that hypothesis.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField Filter Asymptotics
open scoped Classical

namespace Coherent.Mixed

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H) (W : ℕ → ℕ → Set (Place K))
    {U V : Schedule} {b L B : ℝ} {T : Magnitude.Tests}

theorem Sees.sharp (ht : Sees U b T) (hb : 0 < b)
    (hu : Magnitude.Enough (admitted U b)) : Cycles.Both T := by
  obtain ⟨j,_,he⟩ := cutoff b
  have hh : admitted U b = Uses U j := by
    ext n d
    exact exists_congr fun c => and_congr_right fun _ => and_congr_right fun h => (he c h).symm
  rw [hh] at hu
  obtain ⟨r,hr,hm⟩ := Magnitude.enough_iff.mp hu
  apply ht.combine hb hm
  intro c hp hl
  rw [Cycles.both_iff]
  intro f g h
  exact Cycles.boundary_scale hp hr (by norm_num : (0:ℝ) ≤ 2) (by positivity)
    ((Cycles.le_iff hp hb).mpr ((he c hp).mp hl)) h

theorem Compatible.sharp (ht : Compatible U b T) (hb : 0 < b) :
    (Magnitude.Preserves T size ↔ Magnitude.Enough (admitted U b)) ∧
    (Magnitude.Preserves T batchSize ↔ Magnitude.Enough (admitted U b)) :=
  ⟨⟨fun h => ht.tolerates.necessary hb ht.capped (.inl h),fun h => (ht.sees.sharp hb h).1⟩,
    ⟨fun h => ht.tolerates.necessary hb ht.capped (.inr h),fun h => (ht.sees.sharp hb h).2⟩⟩

theorem reads_sharp (hb : 0 < b) (hu : high_capped U b) :
    (Magnitude.Preserves (Reads U b) size ↔ Magnitude.Enough (admitted U b)) ∧
    (Magnitude.Preserves (Reads U b) batchSize ↔ Magnitude.Enough (admitted U b)) :=
  (reads hb hu).sharp hb

theorem places_sharp (hb : 0 < b) (hw : high_capped (cycles H W) b) :
    let data := places h s t W b
    let scale := Magnitude.Enough (admitted (cycles H W) b)
    (Magnitude.Preserves data size ↔ scale) ∧ (Magnitude.Preserves data batchSize ↔ scale) :=
  (local_tests h s t W hb hw).sharp hb

theorem joint_sharp (hb : 0 < b) (hw : high_capped (cycles H W) b)
    (hu : PrefixSmall U b) (hv : PrefixSmall V b) (ht : Probes U b T)
    (hl : 2 ≤ L) (he : 1 ≤ B) :
    let data := joint h s t W T V L B b
    let scale := Magnitude.Enough (admitted (combined H W U V) b)
    (Magnitude.Preserves data size ↔ scale) ∧ (Magnitude.Preserves data batchSize ↔ scale) :=
  (joint_tests h s t W hb hw hu hv ht hl he).sharp hb

theorem joint_sharp_upper (hb : 0 < b) (hl : 2 ≤ L) (he : 1 ≤ B) (ht : Probes U b T)
    (hr : Magnitude.Enough (admitted (combined H W U V) b)) :
    Cycles.Both (joint h s t W T V L B b) := by
  have hs : Sees (cycles H W) b (places h s t W b) := by
    rw [places_eq h s t W hb]
    refine Eventually.of_forall ?_
    intro n f g h d c hc
    exact Cycles.Close.double (fun xs => (Cycles.normalize ..).mp (h d c hc xs))
  exact (hs.together (ht.sees.together ((physical_parity V hl he).sees b))).sharp hb hr

variable {c : ℕ} {D : ℕ → ℕ}

theorem Probes.sharp (ht : Probes U b T) (hb : 0 < b) (hu : PrefixSmall U b) :
    (Magnitude.Preserves T size ↔ Magnitude.Enough (admitted (down U) b)) ∧
    (Magnitude.Preserves T batchSize ↔ Magnitude.Enough (admitted (down U) b)) :=
  (ht.compatible hb hu).sharp hb

theorem Probes.one_sharp (ht : Probes (once D c) b T) (hc : 0 < c) (hb : 0 < b)
    (hD : (fun n => (D n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ))) :
    let ok := 2^(c+1) ≤ b^2 ∧
      (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => (D n:ℝ))
    (Magnitude.Preserves T size ↔ ok) ∧ (Magnitude.Preserves T batchSize ↔ ok) := by
  have hp : PrefixSmall (once D c) b :=
    small ⟨D,sublinear hD,Eventually.of_forall fun _ _ _ hu => hu.1.le⟩
  simpa only [admitted_once hc,Magnitude.interval_iff,Filter.eventually_const] using ht.sharp hb hp

theorem physical_sharp (hc : 0 < c) (hb : 0 < b) (hl : 2 ≤ L) (he : 1 ≤ B)
    (hD : (fun n => (D n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ))) :
    let data := coherent (once D c) (physical L B) b
    let ok := 2^(c+1) ≤ b^2 ∧
      (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => ((2*D n:ℕ):ℝ))
    (Magnitude.Preserves data size ↔ ok) ∧ (Magnitude.Preserves data batchSize ↔ ok) := by
  have hp : PrefixSmall (once D c) b :=
    small ⟨D,sublinear hD,Eventually.of_forall fun _ _ _ hu => hu.1.le⟩
  simpa only [admitted_doubled hc,Magnitude.interval_iff,Filter.eventually_const] using
    (physical_tests hb hp hl he).sharp hb

end Coherent.Mixed

end QGCT.Masking
