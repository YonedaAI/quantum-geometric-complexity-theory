module

public import QGCT.Gap.DualExact

/-!
# A submodular charge for breaking self-duality

The indicator of a non-self-dual wire is a two-row coverage price.
Negation never raises it. It can therefore be added at full weight
to any NOT-only price without increasing the gate budget.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b d : ℕ} {S T : Pool n} {p : SubmodPrice n b}

def asymmetry (S : Pool n) : ℕ := if DualPool S then 0 else 1

theorem asymmetry_le (S : Pool n) : asymmetry S ≤ 1 := by unfold asymmetry; split <;> decide

theorem asymmetry_mono (n : ℕ) : Monotone (asymmetry (n := n)) := by
  intro S T h
  by_cases ht : DualPool T
  · simp [asymmetry,ht,ht.subset h]
  rw [show asymmetry T = 1 from ite_eq_right ht]
  exact asymmetry_le _

theorem asymmetry_square (S T : Pool n) :
    asymmetry (S ∪ T)+asymmetry (S ∩ T) ≤ asymmetry S+asymmetry T := by
  by_cases hs : DualPool S
  · by_cases ht : DualPool T
    · have hu : DualPool (S ∪ T) := by
        intro f hf
        rcases hf with h | h
        · exact hs f h
        exact ht f h
      simp [asymmetry,hs,ht,hu,hs.subset (Set.inter_subset_left (t := T))]
    rw [show asymmetry T = 1 from ite_eq_right ht]
    have hh := asymmetry_mono n (Set.inter_subset_left (s := S) (t := T))
    have := asymmetry_le (S ∪ T)
    omega
  rw [show asymmetry S = 1 from ite_eq_right hs]
  exact Nat.add_le_add (asymmetry_le _) (asymmetry_mono n Set.inter_subset_right)

theorem asymmetry_invariant (n : ℕ) : ProfileInvariant 2 (asymmetry (n := n)) := by
  intro S T h
  have he (U : Pool n) : DualPool U ↔ DualPool (hull 2 U) :=
    ⟨fun hu => hu.hull,fun hu => hu.subset (hull_extensive _ _)⟩
  have hh : DualPool S ↔ DualPool T := by rw [he S,he T,profile_eq_iff.mp h]
  simp only [asymmetry,hh]

theorem asymmetry_step (S : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    asymmetry (insert (applyGate o v) S)+notCost o ≤ asymmetry S+1 := by
  by_cases h : o = .not
  · subst o
    rw [notCost_not,Nat.add_le_add_iff_right]
    by_cases hs : DualPool S
    · have ht : DualPool (insert (applyGate .not v) S) := by
        intro f hf
        rcases Set.mem_insert_iff.mp hf with rfl | he
        · exact (hs _ (hv 0)).neg
        exact hs f he
      simp [asymmetry,hs,ht]
    rw [show asymmetry S = 1 from ite_eq_right hs]
    exact asymmetry_le _
  have hu : notCost o = 0 := by cases o <;> first | contradiction | rfl
  rw [hu,add_zero]
  exact (asymmetry_le _).trans (Nat.le_add_left _ _)

def supplemented {p : SubmodPrice n b} (hp : NotOnly p) : SubmodPrice n b where
  value S := p.value S + asymmetry S*b
  mono _ _ h := Nat.add_le_add (p.mono h) (Nat.mul_le_mul_right _ (asymmetry_mono _ h))
  free := by simp [p.free,asymmetry,dual_inputs]
  submod S T := by
    have hh := Nat.mul_le_mul_right b (asymmetry_square S T)
    rw [add_mul,add_mul] at hh
    have := p.submod S T
    omega
  step S o v hv := by
    have hh := Nat.mul_le_mul_right b (asymmetry_step S o v hv)
    rw [add_mul,add_mul,one_mul] at hh
    have := hp S o v hv
    omega

theorem supplemented_invariant (hp : NotOnly p) : ProfileInvariant 2 (supplemented hp).value := by
  intro S T h
  simp only [supplemented,hp.inversion.1 _ _ h,asymmetry_invariant n _ _ h]

theorem invariantRate_le (d : ℕ) (S : Pool n) :
    invariantRate d S ≤ profileCost d S := by
  obtain ⟨b,hb,p,hp,he,_⟩ := invariant_certificate d S
  rw [← he,div_le_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast profile_greatest (submod_budget p) hp S

theorem asymmetry_lower (S : Pool n) :
    rate (inversionRules n) ∅ S + asymmetry S ≤ invariantRate 2 S := by
  obtain ⟨p,hp,_,_,ho⟩ := inversion_attained (S := S) rfl
  have hh := (supplemented_invariant hp).rate_le (slots_pos _) S
  rw [ho.rate_eq (weighted_access notCost n),score_empty,sub_zero,score_cast]
  simpa only [supplemented,Nat.cast_add,Nat.cast_mul,add_div,
    mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (slots_pos (decrease (panel S))) : 0 < (slots (decrease (panel S)) : ℝ)).ne'] using hh

theorem asymmetry_ceil (S : Pool n) :
    inversions S + asymmetry S ≤ ⌈invariantRate 2 S⌉₊ := by
  obtain ⟨p,hp,_,he⟩ := inversion_certificate S
  have hb := chainBudget_pos n
  have hh := ((supplemented_invariant hp.notOnly).rate_le hb S).trans (Nat.le_ceil _)
  let c := ⌈invariantRate 2 S⌉₊
  have hu : p.value S + asymmetry S*chainBudget n ≤ c*chainBudget n := by
    exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr hb)).mp hh
  have hs : asymmetry S ≤ c :=
    Nat.le_of_mul_le_mul_right ((Nat.le_add_left _ _).trans hu) hb
  have ht : inversions S ≤ c-asymmetry S := by
    rw [← he,Nat.sub_mul]
    omega
  change _ ≤ c
  omega

theorem two_row_rounding (S : Pool n) :
    ⌈invariantRate 2 S⌉₊ ≤ profileCost 2 S ∧
      profileCost 2 S ≤ ⌈invariantRate 2 S⌉₊+1 := by
  refine ⟨Nat.ceil_le.mpr (invariantRate_le 2 S),?_⟩
  have hh := asymmetry_ceil S
  by_cases hs : DualPool S
  · rw [dual_exact hs]
    omega
  rw [asymmetry,ite_eq_right hs] at hh
  have := (two_row_comparison S).2
  omega

theorem dual_rounding (hs : DualPool S) :
    ⌈invariantRate 2 S⌉₊ = profileCost 2 S :=
  le_antisymm (two_row_rounding S).1
    ((dual_exact hs).le.trans ((Nat.le_add_right _ _).trans (asymmetry_ceil S)))

end QGCT.Gap.Slices
