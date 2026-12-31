module

public import QGCT.Masking.WitnessSamples

/-!
# Polynomial masks with an arbitrary predicate on witnesses

A verifier first tests whether the witness is eligible. On each eligible
witness it evaluates the polynomial mask at the pair of payload and
witness words. Only the payload enters the hidden truth table.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

variable {p m b D k t : ℕ}

/-- Reassociate the input blocks by a wire permutation. -/
def regroup (p m b : ℕ) : BitString (p+m+b) ≃ BitString (p+(m+b)) :=
  Equiv.arrowCongr (finCongr (Nat.add_assoc p m b)) (Equiv.refl Bool)

theorem regroup_apply (x : BitString (p+m+b)) (i : Fin (p+(m+b))) :
    regroup p m b x i = x (Fin.cast (Nat.add_assoc p m b).symm i) := rfl

theorem regroup_shift (a x : BitString (p+m+b)) :
    regroup p m b (shift a x) = shift (regroup p m b a) (regroup p m b x) := rfl

theorem regroup_append (z : BitString p) (y : BitString m) (w : BitString b) :
    regroup p m b (Fin.append (Fin.append z y) w) = Fin.append z (Fin.append y w) := by
  funext i
  rw [regroup_apply, Fin.append_assoc]
  simp

theorem regroup_back (x : BitString (p+m+b)) :
    back m b (back p (m+b) (regroup p m b x)) = back (p+m) b x := by
  rw [← append_front_back (n := p+m) (b := b) x,
    ← append_front_back (n := p) (b := m) (front (p+m) b x), regroup_append]
  simp only [back_append]

/-- Number of non-witness wires. -/
abbrev width (m b D : ℕ) := D * (m+b) + m

def eligible (a : BooleanFunction b) := univ.filter fun w => a w = true

variable [NeZero (m+b)]

def checker (D : ℕ) (a : BooleanFunction b) (f : BooleanFunction m) :
    BooleanFunction (width m b D + b) :=
  fun x => a (back (width m b D) b x) &&
    table (m+b) D (f ∘ front m b) (regroup (D*(m+b)) m b x)

theorem checker_supported (D : ℕ) (a : BooleanFunction b) (f : BooleanFunction m) :
    Supported (width m b D) (eligible a) (checker D a f) := by
  intro x w hw
  have ha : a w = false := by simpa [eligible] using hw
  simp [checker,ha]

theorem checker_zero (D : ℕ) (a : BooleanFunction b) (f : BooleanFunction m)
    (x : BitString m) (w : BitString b) :
    checker D a f (Fin.append (Fin.append (fun _ => false) x) w) = (a w && f x) := by
  rw [checker, back_append, regroup_append,table,masked_zero,Function.comp_apply,front_append]

theorem checker_decision_zero (D : ℕ) {a : BooleanFunction b} (ht : 1 ≤ t)
    (ha : t ≤ (eligible a).card) (f : BooleanFunction m) (x : BitString m) :
    decision (width m b D) b t (checker D a f) (Fin.append (fun _ => false) x) = f x := by
  unfold eligible at ha
  cases hx : f x <;> simp [decision,votes,checker_zero,hx,ha,Nat.not_le.mpr ht]

theorem checker_decision_injective (D : ℕ) {a : BooleanFunction b} (ht : 1 ≤ t)
    (ha : t ≤ (eligible a).card) :
    Function.Injective (fun f : BooleanFunction m => decision (width m b D) b t (checker D a f)) := by
  intro f g he
  funext x
  rw [← checker_decision_zero D ht ha f x, ← checker_decision_zero D ht ha g x]
  exact congrFun he _

/-- Matching before taking the witness threshold. The witness bits of
each translation are unchanged by the matching. -/
theorem checker_match (D : ℕ) (a : BooleanFunction b) (f g : BooleanFunction m) :
    WitnessMatch (width m b D) b (checker D a f) (checker D a g) D := by
  intro ℓ hl xs
  let R := regroup (D*(m+b)) m b
  obtain ⟨e,hi,hb,he⟩ := exists_sample_match (wordBasis (m+b)) 0
    (f ∘ front m b) (g ∘ front m b) hl (R ∘ xs)
  let u := R.trans (e.trans R.symm)
  have hu (z) : R (u z) = e (R z) := R.apply_symm_apply _
  have hiu : Function.Involutive u := by
    intro z
    apply R.injective
    rw [hu,hu,hi]
  have hbu (z) : back (width m b D) b (u z) = back (width m b D) b z := by
    rw [← regroup_back,← regroup_back (p := D*(m+b)) (m := m) (b := b) z]
    change back m b (argumentWord D (m+b) (R (u z))) =
      back m b (argumentWord D (m+b) (R z))
    rw [hu,hb]
  refine ⟨u,hiu,hbu,fun z i => ?_⟩
  have hs : back (width m b D) b (shift (u z) (xs i)) =
      back (width m b D) b (shift z (xs i)) := by
    change shift (back (width m b D) b (u z)) (back (width m b D) b (xs i)) = _
    rw [hbu]
    rfl
  rw [checker, checker, hs, regroup_shift, regroup_shift]
  have he' := he (R z) i
  rw [← hu] at he'
  exact congrArg (a (back (width m b D) b (shift z (xs i))) && ·) he'

theorem checker_decision_match {a : BooleanFunction b} (hk : (eligible a).card * k ≤ D)
    (f g : BooleanFunction m) (t : ℕ) :
    SampleAgreement (decision (width m b D) b t (checker D a f))
      (decision (width m b D) b t (checker D a g)) k :=
  (checker_match D a f g).decision (checker_supported _ _ _) (checker_supported _ _ _) hk t

end QGCT.Masking
