module

public import QGCT.Gap.ProfilePatterns

/-!
# An invariant lower envelope for sensitive prices

Minimize the original price over all pools whose profiles contain
the requested ones. To repair a binary gate, add its two operands.
To repair an intersection, insert common generators in both pools.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n d b t : ℕ} {S T : Pool n} {p : SubmodPrice n b}

def envelope (d : ℕ) (p : SubmodPrice n b) (S : Pool n) :=
  sInf {k : ℕ | ∃ U, S ⊆ hull d U ∧ p.value U = k}

theorem envelope_spec (d : ℕ) (p : SubmodPrice n b) (S : Pool n) :
    ∃ U, S ⊆ hull d U ∧ p.value U = envelope d p S :=
  Nat.sInf_mem (s := {k : ℕ | ∃ U, S ⊆ hull d U ∧ p.value U = k})
    ⟨_,S,hull_extensive _ _,rfl⟩

theorem envelope_le (p : SubmodPrice n b) (h : S ⊆ hull d T) :
    envelope d p S ≤ p.value T :=
  Nat.sInf_le (s := {k : ℕ | ∃ U, S ⊆ hull d U ∧ p.value U = k}) ⟨_,h,rfl⟩

theorem envelope_subset (p : SubmodPrice n b) (h : S ⊆ hull d T) :
    envelope d p S ≤ envelope d p T := by
  obtain ⟨U,hu,he⟩ := envelope_spec d p T
  rw [← he]
  exact envelope_le p (h.trans (by simpa using hull_mono d hu))

theorem Sensitive.add_set (hp : Sensitive d t p) (U : Finset (BooleanFunction n))
    (hu : (U : Pool n) ⊆ hull d S) :
    (t+1)*p.value (S ∪ (U : Pool n)) ≤ (t+1)*p.value S + U.card*b := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert f U hf ih =>
    specialize ih (fun _ h => hu (mem_insert_of_mem h))
    have hm := hp _ f (hull_mono d (Set.subset_union_left (t := (U : Pool n)))
      (hu (mem_insert_self _ _)))
    rw [coe_insert,Set.union_insert,card_insert_of_notMem hf,Nat.succ_mul U.card b]
    omega

theorem Sensitive.envelope_lower (hp : Sensitive d t p) (S : Pool n) :
    (t+1)*p.value S ≤ (t+1)*envelope d p S + S.toFinset.card*b := by
  obtain ⟨U,hu,he⟩ := envelope_spec d p S
  have hh := hp.add_set S.toFinset (S := U) (by simpa using hu)
  rw [Set.coe_toFinset,he] at hh
  exact (Nat.mul_le_mul_left _ (p.mono Set.subset_union_right)).trans hh

theorem Sensitive.envelope_step (hp : Sensitive d t p) (S : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    (t+1)*envelope d p (insert (applyGate o v) S) ≤
      (t+1)*envelope d p S + (t+3)*b := by
  obtain ⟨U,hu,he⟩ := envelope_spec d p S
  let A := univ.image v
  have ha : (A : Pool n) ⊆ hull d U := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact hu (hv i)
  have hc : A.card ≤ 2 := card_image_le.trans (by simp; cases o <;> simp)
  have hh := hp.add_set A ha
  rw [he] at hh
  have hg := p.step (U ∪ (A : Pool n)) o v (fun i => Or.inr
    (mem_image_of_mem v (mem_univ i)))
  have hm := Nat.mul_le_mul_left (t+1) hg
  rw [mul_add] at hm
  have ht : S ⊆ hull d (U ∪ (A : Pool n)) := hu.trans (hull_mono d Set.subset_union_left)
  refine (Nat.mul_le_mul_left (t+1) (envelope_le p (hull_insert ht _))).trans (hm.trans ?_)
  rw [show (t+3)*b = (t+1)*b + 2*b by ring]
  have := Nat.mul_le_mul_right b hc
  omega

theorem Sensitive.envelope_square (hp : Sensitive d t p) (S T : Pool n) :
    (t+1)*(envelope d p (S ∪ T) + envelope d p (S ∩ T)) ≤
      (t+1)*(envelope d p S + envelope d p T) + 2*(patternCount n d*b) := by
  obtain ⟨U,hu,he⟩ := envelope_spec d p S
  obtain ⟨V,hv,hf⟩ := envelope_spec d p T
  obtain ⟨A,ha,hg,hc⟩ := generators d (S ∩ T)
  let W := (A : Pool n)
  have h₁ := hp.add_set A (ha.trans (Set.inter_subset_left.trans hu))
  have h₂ := hp.add_set A (ha.trans (Set.inter_subset_right.trans hv))
  rw [he] at h₁
  rw [hf] at h₂
  have hs : S ∪ T ⊆ hull d ((U ∪ W) ∪ (V ∪ W)) :=
    Set.union_subset (hu.trans (hull_mono d
      (Set.subset_union_left.trans Set.subset_union_left)))
      (hv.trans (hull_mono d (Set.subset_union_left.trans Set.subset_union_right)))
  have ht : S ∩ T ⊆ hull d ((U ∪ W) ∩ (V ∪ W)) :=
    hg.trans (hull_mono d (Set.subset_inter Set.subset_union_right Set.subset_union_right))
  have hq := Nat.add_le_add (envelope_le p hs) (envelope_le p ht)
  refine (Nat.mul_le_mul_left _ (hq.trans (p.submod _ _))).trans ?_
  rw [mul_add,mul_add]
  have hh := Nat.mul_le_mul_right b hc
  dsimp only [W]
  omega

end QGCT.Gap.Slices
