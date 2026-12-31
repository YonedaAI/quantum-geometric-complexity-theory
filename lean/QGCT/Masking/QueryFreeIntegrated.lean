module

public import QGCT.Masking.QueryClassicalCompare

/-!
# The joint classification with unrestricted coherent experiments

Local coefficients, classical adaptive transcripts, coherent
experiments with fixed one-norm bounds and unrestricted coherent
experiments may have unrelated schedules. Their informative even
orders are pooled before applying the order threshold.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField Filter Noise
open scoped Classical

namespace Coherent.Free

open Mixed

variable {U V W R : Schedule} {b L B : ℝ} {T : Magnitude.Tests}

def Requests (R U V W : Schedule) := together R (together U (together V W))

theorem all_low (hb : 0 < b) (hl : b < 2) (ht : Probes U b T)
    (hw : Window (Requests R U V W)) :
    let M := pair (pair (Reads R b) (pair T (coherent V (physical L B) b))) (allTests W b)
    ¬ (Magnitude.Preserves M size ∨ Magnitude.Preserves M batchSize) := by
  intro M h
  obtain ⟨F,hf,hh⟩ := sparse hw hb hl
  have he : ∀ᶠ n in atTop, M n (F n) (emptyTable n) := by
    filter_upwards [hh] with n hn
    have hm : 1/(2*b^n) ≤ 1/b^n := one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_left (by positivity) (by norm_num))
    refine ⟨⟨?_,ht.high _ _ _ ?_,?_⟩,?_⟩
    · intro d c hc xs
      have ho : Cycles.Outcomes (fun _ : Experiment n d => True) (F n) (emptyTable n) c
          (1/(2*b^n)) := fun E _ => (hn d c (.inl hc)).symm E
      have hx := ho.close (fun _ _ => trivial) (Nat.le_mul_of_pos_left d (by decide : 0 < 2)) xs
      rw [div_le_iff₀ (by positivity)]
      apply hx.trans_eq
      field_simp
    · exact fun d c hc => ClassicalPath.of_agrees ((hn d c (.inr (.inl hc))).mono hm)
    · exact fun t c hc E _ => ((hn t c (.inr (.inr (.inl hc)))).mono hm).symm E
    exact fun t c hc => (hn t c (.inr (.inr (.inr hc)))).mono hm
  have hz : PolynomiallyBounded (fun n => size (emptyTable n)) :=
    Layers.Bounded.size (R := fun _ => 0) ⟨0,Eventually.of_forall fun _ => le_rfl⟩
      (Eventually.of_forall fun _ => Low.empty _)
  apply hf
  rcases h with hp|hp
  · exact batch_poly_of_size ((hp F _ he).mpr hz)
  exact (hp F _ he).mpr (batch_poly_of_size hz)

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H) (A : ℕ → ℕ → Set (Place K))

def combined (H : Subgroup (Gal(Extension K p m / K))) (A : ℕ → ℕ → Set (Place K))
    (U V W : Schedule) := sources (Mixed.combined H A U V) W

def observations (T : Magnitude.Tests) (V W : Schedule) (L B b : ℝ) :=
  pair (Mixed.joint h s t A T V L B b) (allTests W b)

theorem integrated (hb : 0 < b) (ht : Probes U b T) (hl : 2 ≤ L) (hB : 1 ≤ B)
    (hlow : b < 2 → Window (Requests (cycles H A) U V W))
    (hhigh : 2 ≤ b → high_capped (cycles H A) b ∧ PrefixSmall U b ∧ PrefixSmall V b ∧ Limited W)
    (he : ∀ᶠ n in atTop, admitted (combined H A U V W) b n ⊆ usable (combined H A U V W) b n) :
    let M := observations h s t A T V W L B b
    let ok := Magnitude.Enough (admitted (combined H A U V W) b)
    (Magnitude.Preserves M size ↔ ok) ∧ (Magnitude.Preserves M batchSize ↔ ok) := by
  rcases lt_or_ge b 2 with hw|hw
  · have hh : ¬ Magnitude.Enough (admitted (combined H A U V W) b) := by
      intro hu
      obtain ⟨r,_,hm⟩ := Magnitude.enough_iff.mp hu
      obtain ⟨n,c,_,hp,hi⟩ := hm.exists
      exact (low_power hb hw hp).not_ge hi
    have hs := all_low (L := L) (B := B) hb hw ht (hlow hw)
    unfold observations Mixed.joint
    rw [places_eq h s t A hb]
    exact ⟨iff_of_false (fun hp => hs (.inl hp)) hh,iff_of_false (fun hp => hs (.inr hp)) hh⟩
  obtain ⟨ha,hu,hv,hw'⟩ := hhigh hw
  exact joint hw (joint_tests h s t A hb ha hu hv ht hl hB) hw' he

omit [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)] in
theorem admitted_iff {n d : ℕ} :
    d ∈ admitted (combined H A U V W) b n ↔
      d ∈ visible H A b n ∨
      (∃ t ≥ d, ∃ c ∈ U n t, 0 < c ∧ 2^(c+1) ≤ b^2) ∨
      (∃ t, d ≤ 2*t ∧ ∃ c ∈ V n t, 0 < c ∧ 2^(c+1) ≤ b^2) ∨
      ((2:ℝ)^2 ≤ b^2 ∧ ∃ t, d ≤ 2*t ∧ ∃ c ∈ W n t, 0 < c) := by
  rw [visible_eq]
  constructor
  · rintro ⟨c,(hc|⟨rfl,hh⟩),hp,hi⟩
    · rcases hc with hc|(⟨t,ht,hc⟩|⟨t,ht,hc⟩)
      · exact .inl ⟨c,hc,hp,hi⟩
      · exact .inr (.inl ⟨t,ht,c,hc,hp,hi⟩)
      exact .inr (.inr (.inl ⟨t,ht,c,hc,hp,hi⟩))
    exact .inr (.inr (.inr ⟨hi,hh⟩))
  rintro (⟨c,hc,hp,hi⟩|⟨t,ht,c,hc,hp,hi⟩|⟨t,ht,c,hc,hp,hi⟩|⟨hi,hh⟩)
  · exact ⟨c,.inl (.inl hc),hp,hi⟩
  · exact ⟨c,.inl (.inr (.inl ⟨t,ht,hc⟩)),hp,hi⟩
  · exact ⟨c,.inl (.inr (.inr ⟨t,ht,hc⟩)),hp,hi⟩
  exact ⟨1,.inr ⟨rfl,hh⟩,by decide,hi⟩

end Coherent.Free

end QGCT.Masking
