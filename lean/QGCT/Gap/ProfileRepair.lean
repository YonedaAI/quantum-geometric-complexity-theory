module

public import QGCT.Gap.ProfileEnvelope

/-!
# Repairing an invariant lower envelope

Every sensitivity allowance 1/(t+1) gives an exactly invariant
submodular price. The budget overhead is uniform over targets and
depends only on the number of observable patterns.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n d b t : ℕ} {S T : Pool n} {p : SubmodPrice n b}

def repairCost (n d : ℕ) := 2 + patternCount n d ^ 3

def repaired (d t : ℕ) (p : SubmodPrice n b) (S : Pool n) :=
  (t+1)*envelope d p S + patternCharge d S * (patternCount n d*b)

theorem repaired_subset (t : ℕ) (p : SubmodPrice n b) (h : S ⊆ hull d T) :
    repaired d t p S ≤ repaired d t p T := by
  have hh : patternCharge d S ≤ patternCharge d T :=
    curve_mono _ (card_le_card (patterns_subset.mpr h))
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (envelope_subset p h))
    (Nat.mul_le_mul_right _ hh)

theorem repaired_mono (d t : ℕ) (p : SubmodPrice n b) : Monotone (repaired d t p) :=
  fun _ _ hs => repaired_subset t p (hs.trans (hull_extensive _ _))

theorem Sensitive.repaired_square (hp : Sensitive d t p) (S T : Pool n) :
    repaired d t p (S ∪ T) + repaired d t p (S ∩ T) ≤
      repaired d t p S + repaired d t p T := by
  by_cases hs : S ⊆ hull d T
  · rw [add_comm _ (repaired d t p T)]
    exact Nat.add_le_add (repaired_subset t p (Set.union_subset hs (hull_extensive _ _)))
      (repaired_mono d t p Set.inter_subset_left)
  by_cases ht : T ⊆ hull d S
  · exact Nat.add_le_add (repaired_subset t p (Set.union_subset (hull_extensive _ _) ht))
      (repaired_mono d t p Set.inter_subset_right)
  have hh := Nat.mul_le_mul_right (patternCount n d*b) (patternCharge_strict hs ht)
  have hg := hp.envelope_square S T
  simp only [mul_add] at hg
  simp only [add_mul] at hh
  unfold repaired
  omega

theorem Sensitive.repaired_step (hp : Sensitive d t p) (S : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    repaired d t p (insert (applyGate o v) S) ≤
      repaired d t p S + (t+1+repairCost n d)*b := by
  have hh : patternCharge d (insert (applyGate o v) S) ≤ patternCount n d ^ 2 :=
    Nat.sub_le _ _
  have he := Nat.mul_le_mul_right (patternCount n d*b) hh
  have hg := hp.envelope_step S o v hv
  rw [show (t+1+repairCost n d)*b = (t+3)*b + patternCount n d^2*(patternCount n d*b)
      by unfold repairCost; ring]
  unfold repaired
  omega

def repair {p : SubmodPrice n b} (hp : Sensitive d t p) :
    SubmodPrice n ((t+1+repairCost n d)*b) where
  value S := repaired d t p (S ∪ inputs n) - repaired d t p (inputs n)
  free := by simp
  mono _ _ h := Nat.sub_le_sub_right (repaired_mono d t p (Set.union_subset_union_left _ h)) _
  submod S T := by
    have hs := hp.repaired_square (S ∪ inputs n) (T ∪ inputs n)
    rw [show S ∪ inputs n ∪ (T ∪ inputs n) = S ∪ T ∪ inputs n by ext; simp; tauto,
      show (S ∪ inputs n) ∩ (T ∪ inputs n) = S ∩ T ∪ inputs n by ext; simp; tauto] at hs
    have he (U : Pool n) : repaired d t p (inputs n) ≤ repaired d t p (U ∪ inputs n) :=
      repaired_mono _ _ _ Set.subset_union_right
    have := he (S ∪ T)
    have := he (S ∩ T)
    omega
  step S o v hv := by
    have hh := hp.repaired_step (S ∪ inputs n) o v (fun i => Or.inl (hv i))
    rw [Set.insert_union]
    omega

theorem repair_invariant (hp : Sensitive d t p) : ProfileInvariant d (repair hp).value := by
  intro S T h
  have he : ∀ x : Fin d → BitString n, profile x (S ∪ inputs n) = profile x (T ∪ inputs n) := by
    intro x
    simp only [profile,Set.image_union] at h ⊢
    rw [h x]
  have hu := profile_eq_iff.mp he
  have hh : repaired d t p (S ∪ inputs n) = repaired d t p (T ∪ inputs n) :=
    le_antisymm (repaired_subset _ _ (hu ▸ hull_extensive d _))
      (repaired_subset _ _ (hu.symm ▸ hull_extensive d _))
  simp only [repair,hh]

theorem repair_lower (hp : Sensitive d t p) (S : Pool n) :
    (t+1)*p.value S ≤ (repair hp).value S + S.toFinset.card*b := by
  have hh := hp.envelope_lower S
  have he : envelope d p (inputs n) = 0 :=
    Nat.eq_zero_of_le_zero ((envelope_le p (hull_extensive _ _)).trans p.free.le)
  have hm := Nat.mul_le_mul_left (t+1)
    (envelope_subset p ((Set.subset_union_left (s := S) (t := inputs n)).trans (hull_extensive d _)))
  have hc := Nat.mul_le_mul_right (patternCount n d*b)
    (patternCharge_mono d (Set.subset_union_right (s := S) (t := inputs n)))
  simp only [repair,repaired,he,mul_zero,zero_add]
  omega

theorem repair_singleton (hp : Sensitive d t p) (f : BooleanFunction n) :
    (t+1)*p.value {f} ≤ (repair hp).value {f} + b := by
  simpa using repair_lower hp {f}

end QGCT.Gap.Slices
