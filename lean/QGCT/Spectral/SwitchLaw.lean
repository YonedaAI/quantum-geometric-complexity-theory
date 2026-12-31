module

public import QGCT.Spectral.Switch

/-!
# A full spectral law or a single zero frequency
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

open QGCT.Spectral QGCT.Jets
open scoped Topology

namespace QGCT.Comparison

open Turing.MultiTapeTM.Universal
open scoped InnerProductSpace ENNReal

namespace Switch


variable (s : Bool) (i : ℕ) (d : Word)

def p (k : ℕ) := ∑' j : (onGrid s i d) ⁻¹' ({k} : Set ℕ), mass j

theorem data : Data mass (value s i d) :=
  ⟨fun j => (mass_pos j).le,normalized.summable,fun _ => freq_nonneg _,fun _ => (freq_lt _).le⟩

theorem law : Law (p s i d) frequency :=
  ⟨⟨ordered,freq_nonneg,freq_lt,freq_limit⟩,fun _ => tsum_nonneg (fun _ => (mass_pos _).le),
    (normalized.tsum_fiberwise (onGrid s i d)).summable,
    (normalized.tsum_fiberwise (onGrid s i d)).tsum_eq.le⟩

theorem raw : stream s i d = moments (p s i d) frequency := by
  funext n
  have h := ((data s i d).has n).tsum_fiberwise (onGrid s i d)
  exact (h.congr_fun (g := fun k => p s i d k * frequency k ^ n) fun k => by
    rw [p,← tsum_mul_right]
    apply tsum_congr
    intro j
    have he : onGrid s i d j = k := j.property
    rw [value,he]).tsum_eq.symm

variable {i d}

theorem full (hi : Decides i diagonal) (h : (decodeDesc d).Halts []) (k : ℕ) :
    0 < p s i d k := by
  have hn : ¬Easy s diagonal := by
    cases s
    · exact mt of_poly no_advice
    exact no_advice
  obtain ⟨x,hx,y,hy,hc⟩ := Comparison.split hn k
  obtain ⟨t,ht,hk⟩ := ((always_seen h).and (hi.repeats hx hy hc)).exists
  have he : onGrid s i d (index (encode x y k t)) = k := by
    simp [onGrid,word_index,L,ht,hk]
  exact (normalized.summable.subtype (fun j => onGrid s i d j = k)).tsum_pos
    (fun _ => (mass_pos _).le) ⟨_,he⟩ (mass_pos _)

theorem off (h : ¬(decodeDesc d).Halts []) {n : ℕ} (hn : 0 < n) :
    stream s i d n = 0 := by
  simp [stream,moment,value,onGrid,L,not_seen h,hn.ne']

theorem free_iff (hi : Decides i diagonal) :
    ¬Indexed (stream s i d) ↔ (decodeDesc d).Halts [] := by
  rw [indexed_iff]
  constructor
  · intro h
    by_contra hn
    apply h
    refine ⟨MvPolynomial.X 0,MvPolynomial.X_ne_zero _,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hpos
    simp [shifts,off s hn hpos]
  intro h
  rw [raw]
  exact (law s i d).full_no_recurrence (full s hi h) freq_zero

theorem undecidable (hi : Decides i diagonal) :
    ¬IsDecidable {d | Index.Robust (stream s i d)} encBits := by
  simp_rw [Index.robust_iff,free_iff s hi]
  exact not_isDecidable_halts ([] : Word)

end Switch
end QGCT.Comparison
