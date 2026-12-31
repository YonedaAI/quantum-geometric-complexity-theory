module

public import QGCT.Masking.QuerySignalBoundary

/-!
# Exact low-order information through every physical power and arithmetic transport
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

open Mixed (once)

variable {P : Prop} {L z : ℝ}

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H) {T : ℕ → ℕ}

open Rigidity QGCT.GeometricComplexity

def exact_experiments (k : ℕ) : Magnitude.Tests := fun _ f g =>
  ∀ c, Cycles.Adaptive f g c k 0 ∧
    ∀ t, 2*t≤k → ∀ E : Experiment _ t, Cycles.observed E f c = Cycles.observed E g c

theorem exact_experiments_iff (f g : BooleanFunction n) (k : ℕ) :
    exact_experiments k n f g ↔ Agreement f g k := by
  constructor
  · intro hh d hd xs
    simpa using (Cycles.adaptive_iff ..).mp (hh 1).1 d hd xs
  intro hh c
  have he : ∀ d≤k, ∀ xs : Fin d → BitString n, moment f xs ^ c = moment g xs ^ c :=
    fun d hd xs => congrArg (·^c) (hh d hd xs)
  exact ⟨(Cycles.adaptive_iff ..).mpr he,
    fun _ ht E => Cycles.observed_eq E (fun d hd => he d (hd.trans ht))⟩

theorem signed_grid (f g : BooleanFunction n) (xs : Fin d → BitString n)
    (he : |moment f xs - moment g xs| ≤ 1) : moment f xs = moment g xs := by
  have hz (b : Bool) : (zs b : ZMod 2) = 1 := by cases b <;> decide
  have hh : (↑(zmoment f xs - zmoment g xs) : ZMod 2) = 0 := by
    simp only [Int.cast_sub,zmoment,Int.cast_sum,Int.cast_prod,hz,sub_self]
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
  rw [← zmoment_cast,← zmoment_cast] at he ⊢
  have hl : |zmoment f xs - zmoment g xs| ≤ 1 := by exact_mod_cast he
  rw [abs_le] at hl
  norm_num at ha
  exact_mod_cast (show zmoment f xs = zmoment g xs by omega)

theorem precise_iff (f g : BooleanFunction n) (k : ℕ) :
    Mixed.Reads (window (fun _ => k) 1 True) 2 n f g ↔ Agreement f g k := by
  constructor
  · intro h d hd xs
    have hh := h d 1 ⟨hd,trivial,rfl⟩ xs
    rw [pow_one,pow_one,pow_one,div_le_div_iff_of_pos_right (by positivity)] at hh
    exact signed_grid f g xs hh
  rintro hh d _ ⟨hd,_,rfl⟩ xs
  rw [hh d hd xs,sub_self,abs_zero,zero_div]
  positivity

def complete_markings (k : ℕ) : Magnitude.Tests := fun n f g =>
  exact_experiments k n f g ∧
  BoundedCycleAgreement k (projectors ℂ (translates f)) (projectors ℂ (translates g)) ∧
  WireAgreement h s u (translates f) (translates g) k ∧
  WireTransport h s (translates f) (translates g) k

theorem complete_markings_eq (k : ℕ) :
    complete_markings h s u k = Mixed.Reads (window (fun _ => k) 1 True) 2 := by
  funext n f g
  apply propext
  simp only [complete_markings,exact_experiments_iff,← agreement_iff_cycles,
    ← agreement_iff_wires,← agreement_iff_transport,precise_iff,and_self]

end Coherent.Quotients.Fusion

end QGCT.Masking
