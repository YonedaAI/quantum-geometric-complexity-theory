module

public import QGCT.Uniform.Effective

/-!
# The exact scalar metric from computable swaps alone

Each member of the family is an individual computable measurement.
The supremum is a statement about all the measurements, with no
uniform time bound or effective enumeration.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Encoding Filter
open scoped Classical

namespace QGCT.Uniform

theorem exists_quiet : Nonempty Quiet := by
  obtain ⟨A,ha,hp⟩ := (Set.ssubset_iff_of_subset P_subset_EXP).mp P_ssubset_EXP
  exact ((Quiet.criterion (isDecidable_of_mem_EXP ha)).mp hp).nonempty

namespace Reading

variable (f : Reading) {a : ℝ}

def measured (S : Quiet) := essential (f.commutator S.pair)

theorem quiet_bound (S : Quiet) (U : Universal) (hf : f.EffectiveCuts) :
    f.measured S ≤ essential (f.commutator U.pair) := by
  obtain ⟨b,hb⟩ := (countable_P encBits).exists_eq_range ⟨_,empty_mem_P⟩
  apply le_of_forall_gt
  intro r hr
  obtain ⟨a,ha,h'⟩ := exists_between hr
  obtain ⟨n,hn⟩ := f.finite_oscillation U b hb hf ha
  have hs : ∀ᶠ j in atTop, Same b n (S.pair (j,false)) (S.pair (j,true)) := by
    change ∀ᶠ j in atTop, ∀ i ∈ Set.Iio n, S.pair (j,false) ∈ b i ↔ S.pair (j,true) ∈ b i
    exact (eventually_all_finite (Set.finite_Iio n)).mpr fun i _ =>
      S.quiet _ (hb.symm ▸ Set.mem_range_self i)
  apply lt_of_le_of_lt _ h'
  apply f.essential_le_of_pairs _ ((essential_nonneg _).trans ha.le)
  filter_upwards [hs] with j hj
  exact abs_sub_le_iff.mpr ⟨hn _ _ hj,hn _ _ (fun i hi => (hj i hi).symm)⟩

theorem quiet_cuts (hf : f.EffectiveCuts) (h : ∀ S, f.measured S ≤ a)
    (p q : ℚ) (hp : a < (q:ℝ)-p) :
    Cuts encBits {x | (q:ℝ) < f.value x} {x | (p:ℝ) < f.value x}ᶜ := by
  have h₀ : 0 ≤ a := (essential_nonneg _).trans (h exists_quiet.some)
  have hd : Disjoint {x | (q:ℝ) < f.value x} {x | (p:ℝ) < f.value x}ᶜ := by
    refine Set.disjoint_left.mpr fun x (hx : (q:ℝ) < f.value x) h' => ?_
    exact h' (show (p:ℝ) < f.value x by linarith)
  by_contra hn
  obtain ⟨S,he⟩ := quiet_witness (hf q) (hf p).compl hd hn
  obtain ⟨j,hj⟩ := (f.pairs_of_essential_lt S.pair (lt_of_le_of_lt (h S) hp)).exists
  obtain ⟨hx,hy⟩ := he j
  change (q:ℝ) < f.value (S.pair (j,false)) at hx
  change ¬ (p:ℝ) < f.value (S.pair (j,true)) at hy
  linarith only [hx,hy,(abs_lt.mp hj).2]

theorem computable_metric (hf : f.EffectiveCuts) :
    IsLUB (Set.range f.measured) (2*f.radius) := by
  obtain ⟨U⟩ := exists_universal
  rw [← f.metric_identity U hf]
  constructor
  · rintro _ ⟨S,rfl⟩
    exact f.quiet_bound S U hf
  intro r hr
  obtain ⟨b,hb⟩ := (countable_P encBits).exists_eq_range ⟨_,empty_mem_P⟩
  apply le_of_forall_gt
  intro t ht
  obtain ⟨s,hs,h'⟩ := exists_between ht
  obtain ⟨n,hn⟩ := f.finite_of_cuts b hb (f.quiet_cuts hf
    (fun S => hr (Set.mem_range_self S))) hs
  exact (f.essential_of_oscillation U b (fun i => hb.symm ▸ Set.mem_range_self i) hn).trans_lt h'

end Reading
end QGCT.Uniform
