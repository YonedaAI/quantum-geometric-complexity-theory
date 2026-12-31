module

public import QGCT.Langlands.ArithmeticActive
public import QGCT.Langlands.ArithmeticMarked

/-!
# Simultaneous recognition from the individual wire generators

For a fixed section, simultaneous GL conjugacy of just the signed
Frobenius matrices on the marked wires is equivalent to matching the
marked rows. No auxiliary reference matrix, no copy tensor and no
explicit products of the wires are required in the hypothesis.
Alternating products and inverses recover odd and even moments.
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
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension k p m / k) ⧸ H

theorem relativeFrob_xor (f g : W → Bool) :
    relativeFrob h s (fun x => f x ^^ g x) = probeFrob h s f * (probeFrob h s g)⁻¹ := by
  have he := probeFrob_xor h s (fun x => f x ^^ g x) g
  simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at he
  rw [relativeFrob, he, mul_inv_cancel_right]

theorem probeFrob_xor_relative (f g : W → Bool) :
    probeFrob h s (fun x => f x ^^ g x) = relativeFrob h s g * probeFrob h s f := by
  rw [show (fun x => f x ^^ g x) = (fun x => g x ^^ f x) by funext; rw [Bool.xor_comm],
    probeFrob_xor, relativeFrob]

/-- The conjugators act on the induced space. Only the individual
Frobenius matrices indexed by the marked set occur here. -/
def SimultaneousFrob (f g : W → L → Bool) (S : Finset L) : Prop :=
  ∃ U : GL (Q → W) ℂ, ∀ i ∈ S,
    U * probeFrob h s (fun x => f x i) * U⁻¹ = probeFrob h s (fun x => g x i)

private theorem alternating_word (f g : W → L → Bool) (S : Finset L) (U : GL (Q → W) ℂ)
    (hi : ∀ i ∈ S, U * probeFrob h s (fun x => f x i) * U⁻¹ =
      probeFrob h s (fun x => g x i)) :
    U * probeFrob h s (parityProbe f S) * U⁻¹ = probeFrob h s (parityProbe g S) ∨
    U * relativeFrob h s (parityProbe f S) * U⁻¹ = relativeFrob h s (parityProbe g S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    right
    rw [parityProbe_empty,parityProbe_empty,relativeFrob]
    group
  | @insert i S hn ih =>
    have h1 := hi i (mem_insert_self _ _)
    rw [parityProbe_insert f hn, parityProbe_insert g hn]
    rcases ih (fun j hj => hi j (mem_insert_of_mem hj)) with h2 | h2
    · right
      rw [relativeFrob_xor,relativeFrob_xor,← h1,← h2]
      group
    · left
      rw [probeFrob_xor_relative,probeFrob_xor_relative,← h1,← h2]
      group

theorem SimultaneousFrob.wireL_eq {f g : W → L → Bool} {S : Finset L}
    (hh : SimultaneousFrob h s f g S) : wireL h s f S = wireL h s g S := by
  obtain ⟨U,hi⟩ := hh
  rw [wireL,wireL]
  rcases alternating_word h s f g S U hi with hc|hc
  · rw [probeL_eq_iff_conjugate]
    exact ⟨U, (conjugate_iff_frob k p m _ _ _).mpr hc⟩
  · rw [probeL_eq_iff_count, ← relativeFrob_trace_iff_count h s, ← hc,
      Units.val_mul, Units.val_mul, Matrix.trace_units_conj]

/-- Exact recognition on a single set of labels. The witnessing GL
conjugator is unrestricted, and a matching permutation always suffices. -/
theorem simultaneousFrob_iff_match (f g : W → L → Bool) (S : Finset L) :
    SimultaneousFrob h s f g S ↔
      ∃ e : Equiv.Perm W, ∀ x, ∀ i ∈ S, f x i = g (e x) i := by
  constructor
  · rintro ⟨U,hi⟩
    let a (u : W → L → Bool) (x : W) (i : S) := u x i.val
    have he (T : Finset S) : walshMoment (a f) univ T = walshMoment (a g) univ T := by
      rw [← wireL_eq_iff_moment h s s]
      exact SimultaneousFrob.wireL_eq h s ⟨U,fun i _ => hi i.val i.property⟩
    obtain ⟨e,he⟩ := exists_equiv_of_jointCount_eq (a f) (a g) (Fintype.card W)
      Nat.lt_two_pow_self (fun T _ =>
        pattern_eq_of_walsh (a f) (a g) univ univ T (fun R _ => he R) (fun _ => true))
    exact ⟨e,fun x i hi => congrFun (he x) ⟨i,hi⟩⟩
  · rintro ⟨e,he⟩
    exact ⟨_,fun i hi => induced_probe_transport h s e (fun x => he x i hi) (frob k p m)⟩

theorem simultaneousFrob_iff_perm [Fintype L] (f g : W → L → Bool) :
    SimultaneousFrob h s f g univ ↔ ∃ e : Equiv.Perm W, ∀ x, f x = g (e x) := by
  simp only [simultaneousFrob_iff_match, mem_univ, forall_const, funext_iff]

theorem wireAgreement_iff_simultaneous (f g : W → L → Bool) (d : ℕ) :
    WireAgreement h s s f g d ↔ ∀ S : Finset L, S.card ≤ d → SimultaneousFrob h s f g S := by
  simp only [wireAgreement_iff_markedMatch, MarkedMatch, simultaneousFrob_iff_match]

theorem simultaneousFrob_iff_jointConjugate (f g : W → L → Bool) (S : Finset L) :
    SimultaneousFrob h s f g S ↔ JointConjugate h s s f g S := by
  constructor
  · intro hh
    obtain ⟨e,he⟩ := (simultaneousFrob_iff_match h s f g S).mp hh
    refine ⟨tensorGL (fun _ : Q => basisPerm ℂ e), ?_, ?_⟩
    · exact induced_probe_transport h s (f := fun _ => false) (g := fun _ => false) e
        (fun _ => rfl) (frob k p m)
    exact fun i hi => induced_probe_transport h s e (fun x => he x i hi) (frob k p m)
  · rintro ⟨U,_,hi⟩
    exact ⟨U,hi⟩

/-- For an output and `d` marked inputs it suffices to compare the
corresponding `d+1` signed Frobenius matrices simultaneously. -/
theorem inputAgreement_iff_simultaneous [Fintype L] [DecidableEq L]
    (f g : (L → Bool) → Bool) (d : ℕ) :
    InputAgreement h s s f g d ↔
      ∀ S : Finset L, S.card ≤ d →
        SimultaneousFrob h s (graphRow f) (graphRow g) S.insertNone := by
  simp only [inputAgreement_iff_marked, simultaneousFrob_iff_match, forall_mem_insertNone, graphRow]

end QGCT.Langlands.Arithmetic
