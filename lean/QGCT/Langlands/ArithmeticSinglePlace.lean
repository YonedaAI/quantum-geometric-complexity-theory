module

public import QGCT.Langlands.ArithmeticPlaceTrace
public import QGCT.Langlands.ArithmeticJoint

/-!
# Classification at one arbitrary closed point

Write `d` for the place degree and `r` for the subgroup index. The local
determinant distinguishes acceptance counts at odd degrees. At even
degrees it sees at most the unordered pair of accepting and rejecting
counts, and it sees nothing if `d / gcd(r,d)` is even.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

open Matrix

variable {W L : Type*} [Fintype W] [DecidableEq W]
variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

theorem induced_power_conjugate_iff (f g : W → Bool) (d : ℕ) :
    IsConj (s.induce (probeParameter h f) (frob k p m ^ d))
      (t.induce (probeParameter h g) (frob k p m ^ d)) ↔
    (s.induce (probeParameter h f) (frob k p m ^ d)).val.trace =
      (t.induce (probeParameter h g) (frob k p m ^ d)).val.trace := by
  constructor
  · rw [isConj_iff]
    rintro ⟨U,he⟩
    rw [← he, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]
  · intro he
    have hp (v : CosetSection H) (u : W → Bool) :
        v.induce (probeParameter h u) (frob k p m ^ d) ^ m = 1 := by
      have hu := pow_orderOf_eq_one (frob k p m)
      rw [frob_order] at hu
      rw [← map_pow, ← pow_mul, Nat.mul_comm d, pow_mul, hu, one_pow, map_one]
    rw [isConj_iff_traces (NeZero.ne m) (hp s f) (hp t g)]
    intro j _
    rw [← map_pow, ← map_pow, ← pow_mul]
    exact induced_power_trace_stable h s t f g d j he

theorem probeFactor_eq_iff_coeff (f g : W → Bool) (P : Place k) :
    probeFactor h s f P = probeFactor h t g P ↔
    coeff (degree P) (probeFactor h s f P) = coeff (degree P) (probeFactor h t g P) := by
  refine ⟨congrArg _,fun he => ?_⟩
  unfold probeFactor localFrob at *
  rw [coeff_inverseFactor_degree _ (degree_pos P).ne',
    coeff_inverseFactor_degree _ (degree_pos P).ne', neg_inj] at he
  obtain ⟨U,hU⟩ := isConj_iff.mp ((induced_power_conjugate_iff h s t f g (degree P)).mpr he)
  rw [← hU, inverseFactor_conjugate]

/-- All possible ambiguities of the entire local determinant. -/
theorem probeFactor_eq_iff (f g : W → Bool) (P : Place k) :
    probeFactor h s f P = probeFactor h t g P ↔
      Even (degree P / Nat.gcd H.index (degree P)) ∨ Phase.count f = Phase.count g ∨
        (Even (degree P) ∧ Phase.count f + Phase.count g = Fintype.card W) := by
  rw [probeFactor_eq_iff_coeff, probeFactor, probeFactor, localFrob,
    coeff_inverseFactor_degree _ (degree_pos P).ne',
    coeff_inverseFactor_degree _ (degree_pos P).ne', neg_inj, induced_power_trace_iff]

theorem probeFactor_odd_iff (f g : W → Bool) {P : Place k} (hp : Odd (degree P)) :
    probeFactor h s f P = probeFactor h t g P ↔ probeL h s f = probeL h t g := by
  have hn : ¬ Even (degree P / Nat.gcd H.index (degree P)) :=
    fun he => (Nat.not_even_iff_odd.mpr hp) (he.trans_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))
  simp [probeFactor_eq_iff,hn,(Nat.not_even_iff_odd.mpr hp),probeL_eq_iff_count]

/-- One odd place already decides the complete joint matching question
from parity tests. -/
theorem odd_place_iff_simultaneous (f g : W → L → Bool) (d : ℕ) {P : Place k}
    (hp : Odd (degree P)) :
    (∀ S : Finset L, S.card ≤ d →
      probeFactor h s (parityProbe f S) P = probeFactor h t (parityProbe g S) P) ↔
      ∀ S : Finset L, S.card ≤ d → SimultaneousFrob h s f g S := by
  simp only [probeFactor_odd_iff h s t _ _ hp]
  change WireAgreement h s t f g d ↔ _
  rw [wireAgreement_iff_markedMatch, ← wireAgreement_iff_simultaneous,
    wireAgreement_iff_markedMatch]

/-- Even-degree places cannot detect complementation. -/
theorem probeFactor_complement (f : W → Bool) {P : Place k} (hp : Even (degree P)) :
    probeFactor h s f P = probeFactor h t (fun x => !(f x)) P := by
  rw [probeFactor_eq_iff]
  refine Or.inr (Or.inr ⟨hp,?_⟩)
  simpa [Phase.count, Quantum.accepting] using
    card_filter_add_card_filter_not (s := (univ : Finset W)) (fun x => f x = true)

theorem universal_probeFactor_iff [Nonempty W] (P : Place k) :
    (∀ f g : W → Bool, probeFactor h s f P = probeFactor h t g P →
      Phase.count f = Phase.count g) ↔ Odd (degree P) := by
  constructor
  · intro hh
    by_contra hn
    have he := hh (fun _ => false) _ (probeFactor_complement h s t _
      (Nat.not_odd_iff_even.mp hn))
    exact Fintype.card_ne_zero (α := W) (by simpa [Phase.count, Quantum.accepting] using he.symm)
  · intro hp f g he
    exact (probeL_eq_iff_count h s t f g).mp ((probeFactor_odd_iff h s t f g hp).mp he)

end QGCT.Langlands.Arithmetic
