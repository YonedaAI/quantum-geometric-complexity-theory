module

public import QGCT.Masking.QueryCyclePhysical

/-!
# The joint arithmetic, classical and coherent precision criterion

Arithmetic reads only the requested order. Classical adaptive plans
resolve all orders through their query count. Coherent paths resolve
all orders through twice their query count. The criterion is evaluated
on the union before any asymptotic comparison.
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

def combined (H : Subgroup (Gal(Extension K p m / K))) (W : ℕ → ℕ → Set (Place K))
    (U V : Schedule) : Schedule :=
  together (cycles H W) (together (down U) (doubled V))

def joint (T : Magnitude.Tests) (V : Schedule) (L B b : ℝ) : Magnitude.Tests :=
  pair (places h s t W b) (pair T (coherent V (physical L B) b))

theorem joint_tests (hb : 0 < b) (hw : high_capped (cycles H W) b)
    (hu : PrefixSmall U b) (hv : PrefixSmall V b) (ht : Probes U b T)
    (hl : 2 ≤ L) (he : 1 ≤ B) :
    Compatible (combined H W U V) b (joint h s t W T V L B b) :=
  (local_tests h s t W hb hw).together ((ht.compatible hb hu).together (physical_tests hb hv hl he))

theorem joint_classify (hb : 0 < b) (hw : high_capped (cycles H W) b)
    (hu : PrefixSmall U b) (hv : PrefixSmall V b) (ht : Probes U b T)
    (hl : 2 ≤ L) (he : 1 ≤ B)
    (hc : ∀ n d, ∀ c ∈ combined H W U V n d, 0 < c → Even c → b^2 ≠ 2^(c+1)) :
    let data := joint h s t W T V L B b
    let scale := Magnitude.Enough (admitted (combined H W U V) b)
    (Magnitude.Preserves data size ↔ scale) ∧ (Magnitude.Preserves data batchSize ↔ scale) :=
  (joint_tests h s t W hb hw hu hv ht hl he).classify hb hc

theorem joint_upper (hb : 0 < b) (hl : 2 ≤ L) (he : 1 ≤ B) (ht : Probes U b T)
    (hr : Magnitude.Enough (usable (combined H W U V) b) ∨
      Cycles.Square (admitted (combined H W U V) b)) :
    Cycles.Both (joint h s t W T V L B b) := by
  have hs : Sees (cycles H W) b (places h s t W b) := by
    rw [places_eq h s t W hb]
    refine Eventually.of_forall ?_
    intro n f g h d c hc
    exact Cycles.Close.double (fun xs => (Cycles.normalize ..).mp (h d c hc xs))
  have hp := hs.together (ht.sees.together ((physical_parity V hl he).sees b))
  exact hr.elim (hp.sufficient hb) (hp.square hb)

variable {c : ℕ} {D : ℕ → ℕ}

theorem admitted_doubled (hc : 0 < c) (b : ℝ) (D : ℕ → ℕ) :
    admitted (doubled (once D c)) b =
      Magnitude.interval (fun n => 2*D n) (fun _ => 2^(c+1) ≤ b^2) := by
  ext n d
  constructor
  · rintro ⟨_,⟨_,hd,rfl,rfl⟩,_,he⟩
    exact ⟨hd,he⟩
  exact fun h => ⟨c,⟨D n,h.1,rfl,rfl⟩,hc,h.2⟩

theorem physical_one (hc : 0 < c) (hb : 0 < b) (hl : 2 ≤ L) (he : 1 ≤ B)
    (hD : (fun n => (D n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)))
    (hw : Odd c ∨ b^2 ≠ 2^(c+1)) :
    let data := coherent (once D c) (physical L B) b
    let ok := 2^(c+1) ≤ b^2 ∧
      (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => ((2*D n:ℕ):ℝ))
    (Magnitude.Preserves data size ↔ ok) ∧ (Magnitude.Preserves data batchSize ↔ ok) := by
  have hp : PrefixSmall (once D c) b :=
    small ⟨D,sublinear hD,Eventually.of_forall fun _ _ _ hu => hu.1.le⟩
  have hh := (physical_tests hb hp hl he).classify hb (by
    rintro n d _ ⟨_,_,_,rfl⟩ _ ho
    exact hw.resolve_left (Nat.not_odd_iff_even.mpr ho))
  simpa only [admitted_doubled hc,Magnitude.interval_iff,Filter.eventually_const] using hh

end Coherent.Mixed

end QGCT.Masking
