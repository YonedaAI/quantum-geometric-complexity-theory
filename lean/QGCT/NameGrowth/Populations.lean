module

public import QGCT.NameGrowth.Profile
public import QGCT.NameGrowth.Rates

/-!
# Families of distinct supports with sharp counts

The raw decoder has a one-bit saving at the last frame, so raw
supports use inputs of length L−1 at budget L. A family selected from
error supports may vary with L. Its eventual cardinality suffices for
the transfer, independently of how the representatives were chosen.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Real Finset
open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.SatEntropy QGCT.Quantum.SatRobust
open scoped Topology Classical

namespace QGCT.NameGrowth

def Populated (c : ℕ) (F : ℕ → Finset (Finset ℕ)) : Prop :=
  (∀ᶠ L : ℕ in atTop, F L ⊆ family c L ∧ 0 < (F L).card) ∧
    Sharp c (fun L => (F L).card)

variable {c : ℕ} {f : ℕ → ℕ}

/-- A positive second coefficient excludes a vanishing count even
though the real logarithm of zero is defined to be zero. -/
theorem Sharp.eventually_pos (hf : Sharp c f) : ∀ᶠ L : ℕ in atTop, 0 < f L := by
  have hc : 0 < correction c :=
    div_pos (mul_pos (by norm_num) (scale_pos c)) (log_pos (by norm_num))
  filter_upwards [hf.limit.eventually_const_lt hc] with L hL
  by_contra! hn
  have hz : Real.logb 2 (f L) = 0 := by simp [Nat.eq_zero_of_le_zero hn,Real.logb]
  rw [hz] at hL
  exact hL.not_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (by positivity)) (sqrt_nonneg _))

/-- Moving the index backwards by a fixed amount changes the bounded
remainder by at most a constant in addition to the old error. -/
theorem Sharp.shift_sub (hf : Sharp c f) (a : ℕ) :
    Sharp c (fun L => f (L-a)) := by
  obtain ⟨K,hK,he⟩ := hf
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  have hd := MainTerm.nonneg c a
  refine ⟨K + MainTerm c a,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (M+a+1)] with L hL
  have hp : 0 ≤ log (L:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
  have hl : log ((L-a:ℕ):ℝ) ≤ log (L:ℝ) :=
    log_le_log (by exact_mod_cast (show 0 < L-a by omega))
      (by exact_mod_cast Nat.sub_le L a)
  have hh := MainTerm.increment c (L-a) a
  rw [Nat.sub_add_cancel (by omega : a ≤ L),abs_sub_comm] at hh
  refine (abs_sub_le _ (MainTerm c (L-a)) _).trans ?_
  linarith only [hM (L-a) (by omega),hh,mul_le_mul_of_nonneg_left hl hK.le,
    mul_nonneg hd hp]

theorem Sharp.populated {F : ℕ → Finset (Finset ℕ)} (hf : Sharp c (fun L => (F L).card))
    (hs : ∀ᶠ L : ℕ in atTop, F L ⊆ family c L) : Populated c F :=
  ⟨hs.and hf.eventually_pos,hf⟩

theorem family_populated (c : ℕ) : Populated c (family c) :=
  ⟨Eventually.of_forall fun L => ⟨Subset.refl _,number_pos c L⟩,number_sharp c⟩

theorem unit_populated : Populated 11 unitKeys := by
  refine Sharp.populated unit_sharp (Eventually.of_forall fun L => ?_)
  rw [family_units]
  exact units_budget L

theorem raw_populated : Populated 1 (fun L => univ.image (@keys (L-1))) := by
  refine Sharp.populated (raw_sharp.shift_sub 1) ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  intro S hS
  exact mem_family.mpr ((raw_support.mp hS).1.trans_eq (Nat.sub_add_cancel hL))

theorem errors_populated {σ : ℕ → Signature} (C : ∀ L : ℕ, Circuit (σ L) L 1)
    (B : ∀ L, Interpretation (σ L) Bool)
    (hh : ∀ᶠ L in atTop, (C L).FanInAtMost 2 ∧ (C L).size + 426 ≤ L) :
    Populated 11 (fun L => (wrong (C L) (B L)).image keys) := by
  refine Sharp.populated (errors_sharp C B hh).2 (Eventually.of_forall fun L => ?_)
  rw [family_units]
  exact (mistakes_units _ _).trans (units_budget L)

/-- This applies to any choice of maximum error antichains after
passing to their sets of variable supports. -/
theorem antichain_populated {σ : ℕ → Signature} (C : ∀ L : ℕ, Circuit (σ L) L 1)
    (B : ∀ L, Interpretation (σ L) Bool)
    (hh : ∀ᶠ L in atTop, (C L).FanInAtMost 2 ∧ (C L).size + 426 ≤ L)
    (A : ℕ → Finset (Finset ℕ))
    (hA : ∀ᶠ L in atTop, A L ⊆ (wrong (C L) (B L)).image keys ∧
      (A L).card = errorWidth (C L) (B L)) :
    Populated 11 A := by
  apply Sharp.populated
  · obtain ⟨K,hK,he⟩ := (errors_sharp C B hh).1
    refine ⟨K,hK,?_⟩
    filter_upwards [he,hA] with L hL ha
    rwa [ha.2]
  filter_upwards [hA,(errors_populated C B hh).1] with L ha hL
  exact ha.1.trans hL.1

end QGCT.NameGrowth
