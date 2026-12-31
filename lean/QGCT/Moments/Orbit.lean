module

public import QGCT.GeometricComplexity.EquationDegree
public import QGCT.Moments.Experiment
public import QGCT.Moments.Transfer

/-!
# Geometric separation of probes

The easy variety is the Zariski closure of the union of the left-right
orbits of marked parity projectors. Any separating equation suffices to
exclude the target. The public threshold is equivalent to the existence
of an equation of bounded degree, in which case one principal minor works.
The degree is measured in matrix entries and has an exponential floor.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Cslib
open QGCT.GeometricComplexity
open QGCT.GeometricComplexity.Orbit

namespace QGCT.Moments

abbrev MarkedBasis (n m k : ℕ) := Option (Trials n m (2*k))

variable {n m k : ℕ} (f : BooleanFunction n) (z : Fin m → BitString n)
    (H : BooleanFunction n → Prop)

namespace Probe

def mark (D : Probe n m) (g : BooleanFunction n) (k : ℕ) : Matrix (MarkedBasis n m k) (MarkedBasis n m k) ℂ :=
  Phase.pointed (D.evenFlag g k)

def comparison (D : Probe n m) (k : ℕ) (H : BooleanFunction n → Prop) :=
  {A | ∃ g, H g ∧ D.mark g k = A}

def Outside (D : Probe n m) (k : ℕ) (f : BooleanFunction n) (H : BooleanFunction n → Prop) :=
  D.mark f k ∉ hull (D.comparison k H)

def BoundedEquation (D : Probe n m) (k : ℕ) (f : BooleanFunction n)
    (H : BooleanFunction n → Prop) : Prop :=
  ∃ p : Equation (MarkedBasis n m k), p.totalDegree ≤ cutoff n m k ∧
    Orbit.Separates (D.comparison k H) (D.mark f k) p

def ByMinor (D : Probe n m) (k : ℕ) (f : BooleanFunction n)
    (H : BooleanFunction n → Prop) : Prop :=
  ∃ i : Fin (cutoff n m k) ↪ MarkedBasis n m k,
    atMatrix (D.mark f k) (minor i i) = 1 ∧
      ∀ A ∈ hull (D.comparison k H), atMatrix A (minor i i) = 0

variable (D : Probe n m)

theorem outside_iff :
    D.Outside k f H ↔ ∀ g, H g → D.gain g k < D.gain f k := by
  unfold Outside mark
  rw [pointed_outside]
  have he (g : BooleanFunction n) :
      (D.mark g k).rank < (D.mark f k).rank ↔ D.gain g k < D.gain f k := by
    change D.level g k < D.level f k ↔ _
    rw [D.level_eq, D.level_eq, Nat.add_lt_add_iff_right]
    rw [← Nat.cast_lt (α := ℝ)]
    constructor <;> intro h <;> linarith only [D.gain_identity g (k := k), D.gain_identity f (k := k), h]
  constructor
  · intro h g hg
    exact (he g).mp (h _ ⟨g,hg,rfl⟩)
  rintro h _ ⟨g,hg,rfl⟩
  exact (he g).mpr (h g hg)

theorem outside_escapes (h : D.Outside k f H) : ¬ H f :=
  fun hf => (D.outside_iff f H |>.mp h f hf).false

theorem rank_floor (g : BooleanFunction n) : 2^n*m^(2*k)+2 ≤ 2*(D.mark g k).rank := by
  change _ ≤ 2*D.level g k
  rw [D.level_eq]
  have he : 2^n*m^(2*k) ≤ 2*Phase.count (D.evenFlag g k) := by
    have hr : (2:ℝ)^n*m^(2*k) ≤ 2*(Phase.count (D.evenFlag g k):ℝ) := by
      rw [D.gain_identity]
      exact le_add_of_nonneg_right (D.gain_nonneg g)
    exact_mod_cast hr
  omega

theorem degree_floor {p : Equation (MarkedBasis n m k)} {g : BooleanFunction n}
    (hg : H g) (hp : Orbit.Separates (D.comparison k H) (D.mark f k) p) :
    2^n*m^(2*k)+4 ≤ 2*p.totalDegree := by
  have hl := (hp.1 _ ⟨g,hg,rfl⟩).degree (fun he => hp.2 (by rw [he,map_zero]))
  have hb := D.rank_floor (k := k) g
  omega

theorem equation_below (h : D.BoundedEquation k f H) : ∀ g, H g → D.Below g k := by
  obtain ⟨p,hp,hs⟩ := h
  intro g hg
  exact (D.below_rank g).mpr (((hs.1 _ ⟨g,hg,rfl⟩).degree (fun he =>
    hs.2 (by rw [he,map_zero]))).trans_le hp)

theorem equation_outside (h : D.BoundedEquation k f H) : D.Outside k f H := by
  obtain ⟨p,_,hp⟩ := h
  exact fun hh => hp.2 (hh p hp.1)

theorem minor_equation (h : D.ByMinor k f H) : D.BoundedEquation k f H := by
  obtain ⟨i,hi,hs⟩ := h
  refine ⟨minor i i, minor_degree _ _, ?_, by rw [hi]; exact one_ne_zero⟩
  intro A ha U V
  apply hs
  exact mem_hull_of_rank ha ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

end Probe

theorem below_minor (h : ∀ g, H g → (labelled f z).Below g k) :
    (labelled f z).ByMinor k f H := by
  have he := le_of_not_gt (mt ((labelled f z).below_rank f).mpr
    (labelled_high (k := k) f z))
  obtain ⟨i,hi⟩ := pointed_minor _ he
  refine ⟨i,hi,?_⟩
  intro A ha
  apply ha
  rintro _ ⟨g,hg,rfl⟩
  exact minor_vanishes _ _ (((labelled f z).below_rank g).mp (h g hg))

theorem minor_iff : (labelled f z).ByMinor k f H ↔ ∀ g, H g → (labelled f z).Below g k :=
  ⟨fun h => (labelled f z).equation_below f H ((labelled f z).minor_equation f H h),
    below_minor f z H⟩

theorem equation_iff :
    (labelled f z).BoundedEquation k f H ↔ ∀ g, H g → (labelled f z).Below g k :=
  ⟨(labelled f z).equation_below f H, fun h =>
    (labelled f z).minor_equation f H (below_minor f z H h)⟩

theorem detects_iff : Detects k m f H ↔ ∃ z : Fin m → BitString n,
    ∀ g, H g → (labelled f z).Below g k := by
  simp only [Detects,Probe.Below,labelled_gain]

end QGCT.Moments
