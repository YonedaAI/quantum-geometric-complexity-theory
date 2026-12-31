module

public import QGCT.Masking.QueryDisjoint

/-!
# Amplification and exact discrimination of two orbitwise probabilities

For a translation-invariant projective experiment costing t calls,
consider two tables with probabilities p and q, and suppose 2q ≤ p.
With 128Lt calls one can either obtain a gap of at least L²p/8 or
distinguish every translate of the two tables without error.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum Real

namespace Coherent

variable {n t T l : ℕ} {f g : BooleanFunction n} {ε : ℝ}

structure Ready (E : Experiment n t) : Prop where
  waits : Waits E.x
  project : E.A.IsSymmetricProjection
  invariant : ∀ h a, E.accept (translates h a) = E.accept h

namespace Experiment

variable (E : Experiment n t)

def unitary (h : BooleanFunction n) := evolve E.U (bitOracle E.Z h) t

theorem word : Word (bitOracle E.Z) t E.unitary := Word.evolve _ _ _

theorem probability (h : BooleanFunction n) :
    prob E.A (E.unitary h E.x) = E.accept h := by rw [unitary,evolve_apply]; rfl

theorem range (h : BooleanFunction n) : 0 ≤ E.accept h ∧ E.accept h ≤ 1 := by
  rw [← E.probability h]
  simpa only [LinearIsometryEquiv.norm_map,E.unit,one_pow] using E.effect (E.unitary h E.x)

end Experiment

namespace Ready

variable {E : Experiment n t} (hE : Ready E)

theorem phase (hE : Ready E) (u : BooleanFunction n) (a : BitString n) :
    inner ℂ E.x (conjugateFlip hE.project (E.unitary (translates u a)) E.x) =
      (cos (angle (E.accept u)):ℂ) := by
  rw [conjugate_inner _ _ E.unit,E.probability,hE.invariant,cos_angle (E.range u).1
    (E.range u).2]

theorem exact_test (hE : Ready E) (hh : 2 * E.accept g ≤ E.accept f)
    (hl : 1/2 < l * angle (E.accept f)) (hT : 128*l*t ≤ T) : Disjoint f g T := by
  obtain ⟨r,w,hr,hw,ha,hb⟩ := cancelling (E.range g).1 (E.range f).2 hh hl
  have ht : 64*l*(t+t) ≤ T := (show 64*l*(t+t) = 128*l*t by ring).le.trans hT
  apply (E.word.power_family hE.project E.unit hE.waits hw hr ht).disjoint
  intro a b
  exact cancelled E.unit (conjugate_involution _ _) (conjugate_involution _ _)
    (hE.phase f a) (hE.phase g b) ha hb

theorem short_test (hE : Ready E) (hT : l*(t+t) ≤ T) :
    ∃ A : Experiment n T, ∀ u a,
      A.accept (translates u a) = cos (l*angle (E.accept u)) ^ 2 := by
  have hh := E.word.power hE.project E.unit hE.waits l hT
  obtain ⟨A,hA⟩ := hh.test (scaledRankOne_symmetric E.x 1)
    (scaledRankOne_isEffect E.x 1 zero_lt_one (by rw [E.unit,one_pow]))
  refine ⟨A,fun u a => ?_⟩
  rw [hA,prob_scaledRankOne,turns_inner E.unit (conjugate_involution _ _) (hE.phase u a),
    Complex.norm_real,Real.norm_eq_abs,sq_abs,div_one]

theorem lower (hE : Ready E) (hh : 2 * E.accept g ≤ E.accept f)
    (hT : 128*l*t ≤ T) (he : ε < 1) (hc : Close f g T ε) :
    (l:ℝ)^2 * E.accept f ≤ 8 * ε := by
  rcases le_or_gt (l * angle (E.accept f)) (1/2) with hl|hl
  · have ht : l*(t+t) ≤ T := (show l*(t+t) ≤ 128*l*t by nlinarith).trans hT
    obtain ⟨A,hA⟩ := hE.short_test ht
    have ha := hc.constant_gap A (hA f) (hA g)
    have hb := short_gap (E.range g).1 (E.range f).2 hh hl
    linarith only [hb,(abs_le.mp ha).1]
  exact False.elim ((hE.exact_test hh hl hT).excludes he hc)

end Ready
end Coherent

end QGCT.Masking
