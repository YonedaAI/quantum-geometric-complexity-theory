module

public import QGCT.Masking.QueryAlternative
public import QGCT.Masking.QueryAmplification

/-!
# One amplified binary test against a whole comparison class

Either a short majority of translated hypotheses computes the target,
or one experiment distinguishes the target from every comparison
function. Its probability is invariant under translating the supplied
table. The visible gap exceeds B² / (2·2ⁿ).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting

namespace Coherent

variable {n m B q t s : ℕ} {f g : BooleanFunction n} {H : BooleanFunction n → Prop}
    {ε : ℝ}

def Certifies (B : ℕ) (f : BooleanFunction n) (H : BooleanFunction n → Prop)
    (E : Experiment n t) : Prop :=
  (∀ h a, E.accept (translates h a) = E.accept h) ∧
    (B:ℝ)^2 ≤ 2^n * E.accept f ∧ ∀ g, H g → 2 * (2:ℝ)^n * E.accept g < (B:ℝ)^2

theorem Certifies.gap {E : Experiment n t} (h : Certifies B f H E) (hg : H g) :
    (B:ℝ)^2 < 2 * (2:ℝ)^n * (E.accept f - E.accept g) := by
  linarith only [h.2.1,h.2.2 _ hg]

theorem Certifies.excludes {E : Experiment n t} (h : Certifies B f H E)
    (hg : H g) (he : 2*ε*2^n ≤ (B:ℝ)^2) : ¬ Close f g t ε := by
  intro hc
  have hh := hc E.Z E.x E.unit E.U E.A E.symm E.effect
  have ht (u : BooleanFunction n) : total u E.x E.U E.A t = 2^n * E.accept u := by
    change ∑ a, E.accept (translates u a) = _
    simp only [h.1,sum_const,card_univ,rows,nsmul_eq_mul]
    push_cast
    rfl
  rw [ht,ht] at hh
  linarith only [he,h.gap hg,(le_abs_self _).trans hh]

namespace Amplifier

def trial {z : Fin m → BitString n} (hb : Bounded B f z) (hm : 0 < m) (d : ℕ) :
    Experiment n (d+1) :=
  let _ : Nonempty (Index m d) := ⟨fun _ => ⟨0,hm⟩⟩
  { Z := Index m d × Bool
    x := start n m d
    unit := start_unit n d hm
    U := unitaries d hb
    A := ray n _
    symm := (ray_projection n _).isSymmetric
    effect := ray_effect n _ }

theorem trial_formula {z : Fin m → BitString n} (hb : Bounded B f z)
    (hm : 0 < m) (d : ℕ) (g : BooleanFunction n) :
    (trial hb hm d).accept g =
      (B:ℝ)^2 * Moments.response (d+1) f z g / ((2:ℝ)^n * m^(2*(d+1))) :=
  probability hb hm g d

theorem Witness.prepares (hw : Witness B t m f H) (ht : 0 < t) (hm : 0 < m)
    (hB : 0 < B) : ∃ E : Experiment n t, Ready E ∧ Certifies B f H E := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨z,hb,hh⟩ := hw
  let _ : Nonempty (Index m d) := ⟨fun _ => ⟨0,hm⟩⟩
  have hi : ∀ h a, (trial hb hm d).accept (translates h a) = (trial hb hm d).accept h := by
    intro h a
    rw [trial_formula,trial_formula,translation]
  refine ⟨trial hb hm d,⟨start_waits n m d,ray_projection _ _,hi⟩,hi,?_,fun g hg => ?_⟩
  · rw [trial_formula,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hu := mul_le_mul_of_nonneg_left (response_self (k := d+1) f z)
      (by positivity : (0:ℝ) ≤ 2^n * (B:ℝ)^2)
    linarith only [hu]
  · rw [trial_formula,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    have hu := mul_lt_mul_of_pos_left (hh g hg) (by positivity : (0:ℝ) < 2^n * (B:ℝ)^2)
    rw [Nat.succ_eq_add_one] at hu
    linarith only [hu]

theorem Witness.certifies (hw : Witness B t m f H) (ht : 0 < t) (hm : 0 < m)
    (hB : 0 < B) : ∃ E : Experiment n t, Certifies B f H E := by
  obtain ⟨E,_,he⟩ := hw.prepares ht hm hB
  exact ⟨E,he⟩

theorem separate [Fintype {g // H g}]
    (hc : Fintype.card {g // H g} ≤ 2^q) (hH : Valid H)
    (hB : 0 < B) (hr : Resolves n B t) (f : BooleanFunction n) :
    (∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f) ∨
      ∃ E : Experiment n t, Certifies B f H E := by
  apply (alternative hc hH hB hr f).imp_right
  exact fun hw => hw.certifies hr.pos (by unfold tests Game.samples; positivity) hB

theorem reconstruct [Fintype {g // H g}]
    (hc : Fintype.card {g // H g} ≤ 2^q) (hH : Valid H)
    (hB : 0 < B) (hr : Resolves n B t) (he : 2*ε*2^n ≤ (B:ℝ)^2) (hg : H g)
    (hh : Close f g t ε) :
    ∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f := by
  rcases separate hc hH hB hr f with h|⟨E,hE⟩
  · exact h
  exact False.elim (hE.excludes hg he hh)

end Amplifier
end Coherent

end QGCT.Masking
