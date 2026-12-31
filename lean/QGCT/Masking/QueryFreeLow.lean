module

public import QGCT.Masking.QueryFreeMixed

/-!
# A common sparse obstruction below inverse table-size precision

Below base two even all coherent measurements at polynomially many
queries and polynomially bounded powers fail to preserve either
resource. The same sparse family can absorb any additional comparison
that tolerates sufficiently small powered coefficient errors.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Noise
open scoped Classical

namespace Coherent.Free

open Mixed

variable {U V : Schedule} {b : ℝ} {T : Magnitude.Tests}
    {j : ℕ} {D : ℕ → ℕ}

def Window (U : Schedule) := ∃ D, PolynomiallyBounded D ∧
  ∀ᶠ n in atTop, ∀ d, ∀ c ∈ U n d, 0 < c → d ≤ D n ∧ c ≤ D n

theorem low_power (hb : 0 < b) (hl : b < 2) (hc : 0 < j) : b^2 < 2^(j+1) :=
  (show b^2 < (2:ℝ)^2 by nlinarith).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

theorem Window.together (hu : Window U) (hv : Window V) : Window (Mixed.together U V) := by
  obtain ⟨D,hd,hu⟩ := hu
  obtain ⟨E,he,hv⟩ := hv
  refine ⟨fun n => D n + E n,by fun_prop,?_⟩
  filter_upwards [hu,hv] with n hn hm
  rintro d c (hc|hc) hp
  · obtain ⟨h₁,h₂⟩ := hn d c hc hp
    exact ⟨h₁.trans (Nat.le_add_right ..),h₂.trans (Nat.le_add_right ..)⟩
  obtain ⟨h₁,h₂⟩ := hm d c hc hp
  exact ⟨h₁.trans (Nat.le_add_left ..),h₂.trans (Nat.le_add_left ..)⟩

theorem Limited.window (hu : Limited U) (hb : 0 < b) (hl : b < 2) (hc : high_capped U b) :
    Window U := by
  obtain ⟨j,hj⟩ := hu
  obtain ⟨D,hD,hd⟩ := hc
  refine ⟨fun n => D n+j,by fun_prop,?_⟩
  filter_upwards [hj,hd] with n hn hm
  exact fun d c he hp => ⟨(hm d c he hp (low_power hb hl hp)).trans (Nat.le_add_right ..),
    (hn d c he).trans (Nat.le_add_left ..)⟩

theorem ordinary (hd : PolynomiallyBounded D) (hb : 1 < b) (hl : b < 2) :
    ∃ F : Tables, (¬ PolynomiallyBounded (fun n => batchSize (F n))) ∧
      ∀ᶠ n in atTop, ∀ t ≤ D n, Coherent.Close (F n) (emptyTable n) t (1/b^n) := by
  have hp : 0 < b := by linarith
  have ha : Admissible (fun n => 1/b^n) := by
    filter_upwards [growth_geometric (p := fun _ => 8) (by fun_prop) hb] with n hn
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by simpa using hn)⟩
  obtain ⟨F,hf,hh⟩ := ball_test emptyTable (fun n => D n ^ 2) ha
  refine ⟨F,fun h => ?_,?_⟩
  · obtain ⟨p,hp',hu⟩ := (sparseScale_iff ha).mp (hh h)
    apply hl.not_ge
    apply (geometric_iff hp).mp
    refine ⟨fun n => D n^2 * p n,by fun_prop,?_⟩
    filter_upwards [hu] with n hn
    rw [Nat.cast_mul]
    exact hn.2
  filter_upwards [hf,ha] with n hn he
  intro t ht Z _ x hx G A hs hA
  apply (sparse_bound _ _ hx _ _ hs hA t).trans
  have hu := radius_lower (n := n) (k := D n ^ 2) he.1
  rw [Nat.cast_pow] at hu
  apply le_trans _ hu
  gcongr
  exact hn.1

theorem sparse (hw : Window U) (hb : 0 < b) (hl : b < 2) :
    ∃ F : Tables, (¬ PolynomiallyBounded (fun n => batchSize (F n))) ∧
      ∀ᶠ n in atTop, ∀ t, ∀ c ∈ U n t,
        Agrees (F n) (emptyTable n) c t (1/(2*b^n)) := by
  obtain ⟨D,hd,hu⟩ := hw
  obtain ⟨w,hw,hw'⟩ := exists_between (max_lt (by norm_num : (1:ℝ) < 2) hl)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hw
  obtain ⟨F,hf,hh⟩ := ordinary hd h₁ hw'
  refine ⟨F,hf,?_⟩
  filter_upwards [hu,hh,growth_geometric (p := fun n => 2*D n) (by fun_prop)
    ((one_lt_div hb).mpr h₂)] with n hn he hs
  intro t c hc
  rcases Nat.eq_zero_or_pos c with rfl|hp
  · exact any_zero (by positivity)
  obtain ⟨h₃,h₄⟩ := hn _ _ hc hp
  apply (of_close (he _ h₃) c).mono
  rw [div_pow,Nat.cast_mul,Nat.cast_ofNat,le_div_iff₀ (by positivity)] at hs
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (c:ℝ),
    mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₄)
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans hs

theorem insufficient (hb : 0 < b) (hl : b < 2) (ht : Tolerates U b T)
    (hw : Window (together U V)) :
    ¬(Magnitude.Preserves (pair T (allTests V b)) size ∨
      Magnitude.Preserves (pair T (allTests V b)) batchSize) := by
  intro h
  obtain ⟨a,ha,ha'⟩ := exists_between hl
  have hap := hb.trans ha
  obtain ⟨F,hf,hh⟩ := sparse hw hap ha'
  have he : ∀ᶠ n in atTop, pair T (allTests V b) n (F n) (emptyTable n) := by
    filter_upwards [hh,ht a ha] with n hn hu
    constructor
    · apply hu
      · rintro d ⟨c,_,hp,hi⟩
        exact ((low_power hb hl hp).not_ge hi).elim
      intro d c hc xs
      have ho : Cycles.Outcomes (fun _ : Experiment n d => True) (F n) (emptyTable n) c
          (1/(2*a^n)) := fun E _ => (hn d c (.inl hc)).symm E
      have hx := ho.close (fun _ _ => trivial) (Nat.le_mul_of_pos_left d (by decide : 0 < 2)) xs
      rw [div_le_iff₀ (by positivity)]
      apply hx.trans_eq
      field_simp
    intro t c hc
    apply (hn t c (.inr hc)).mono
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_left₀ hb.le ha.le n).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hz : PolynomiallyBounded (fun n => size (emptyTable n)) :=
    Layers.Bounded.size (R := fun _ => 0) ⟨0,Eventually.of_forall fun _ => le_rfl⟩
      (Eventually.of_forall fun _ => Low.empty _)
  apply hf
  rcases h with hp|hp
  · exact batch_poly_of_size ((hp F _ he).mpr hz)
  exact (hp F _ he).mpr (batch_poly_of_size hz)

theorem classify_joint (hb : 0 < b) (ht : Compatible U b T) (hv : Limited V)
    (hl : b < 2 → Window (together U V))
    (he : ∀ᶠ n in atTop, admitted (sources U V) b n ⊆ usable (sources U V) b n) :
    let M := pair T (allTests V b)
    let ok := Magnitude.Enough (admitted (sources U V) b)
    (Magnitude.Preserves M size ↔ ok) ∧ (Magnitude.Preserves M batchSize ↔ ok) := by
  rcases lt_or_ge b 2 with h|h
  · have hs := insufficient hb h ht.tolerates (hl h)
    have hw : ¬ Magnitude.Enough (admitted (sources U V) b) := by
      intro hu
      obtain ⟨r,_,hm⟩ := Magnitude.enough_iff.mp hu
      obtain ⟨n,c,_,hp,hi⟩ := hm.exists
      exact (low_power hb h hp).not_ge hi
    exact ⟨iff_of_false (fun hp => hs (.inl hp)) hw,iff_of_false (fun hp => hs (.inr hp)) hw⟩
  exact joint h ht hv he

end Coherent.Free

end QGCT.Masking
