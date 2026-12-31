module

public import QGCT.Gap.BackgroundRelease

/-!
# Substitution with an integer credit for designated wires

Each designated wire is counted once in each pool. The remaining
charge is measured after substitution, relative to the value of
the supplied background. The gate budget does not change.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Background

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {H : Pool n} {W : Pool m} {φ : BitString m → BitString n}
  {A B : Multiset (Pool n)}

open Tournament Voting

open Slices.Cut (run_units)

namespace Release

variable (h : Release φ H W)

def restore (p : SubmodPrice m b) : SubmodPrice n b where
  value S := p.value (transport φ W S) - p.value W + spent H S * b
  mono _ _ he := Nat.add_le_add
    (Nat.sub_le_sub_right (p.mono (transport_mono _ _ he)) _)
    (Nat.mul_le_mul_right _ (spent_mono _ he))
  free := by
    have hw : transport φ W (Cslib.Circuits.inputs n) = W := by
      apply Set.union_eq_self_of_subset_right
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      exact h.inputs ⟨i,rfl⟩
    simp [hw,h.free]
  submod S T := by
    have hi := p.mono (Set.subset_inter
      (transport_mono φ W (Set.inter_subset_left (s:=S) (t:=T)))
      (transport_mono φ W Set.inter_subset_right))
    have hu := p.submod (transport φ W S) (transport φ W T)
    have hl (X : Pool n) : p.value W ≤ p.value (transport φ W X) := p.mono Set.subset_union_left
    have hl₁ := hl (S ∪ T)
    have hl₂ := hl (S ∩ T)
    have hh := Nat.mul_le_mul_right b (spent_square H S T)
    rw [Nat.add_mul,Nat.add_mul] at hh
    rw [transport_union] at hl₁ ⊢
    omega
  step S o v hv := by
    obtain ⟨d,hd,he⟩ := h.step S o v hv
    have ht := run_units p hd
    have hl : p.value W ≤ p.value (transport φ W (insert (applyGate o v) S)) :=
      p.mono Set.subset_union_left
    have hu := Nat.mul_le_mul_right b he
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at hu
    omega

include h

theorem restore_value (p : SubmodPrice m b) (S : Pool n) :
    (h.restore p).value S = p.value (transport φ W S) - p.value W + spent H S*b := rfl

theorem lower (p : SubmodPrice m b) (hh : H ⊆ S) {U : Pool m}
    (hu : U ⊆ transport φ W S) :
    p.value U - p.value W + Nat.card H*b ≤ (h.restore p).value S := by
  rw [h.restore_value,spent_all hh]
  exact Nat.add_le_add_right (Nat.sub_le_sub_right (p.mono hu) _) _

theorem zero (p : SubmodPrice m b) {T : Pool n} (ht : ∀ f ∈ T, f ∘ φ ∈ W) (hd : Disjoint T H) :
    (h.restore p).value T = 0 := by
  have hw : transport φ W T = W := by
    apply Set.union_eq_self_of_subset_right
    rintro _ ⟨f,hf,rfl⟩
    exact ht _ hf
  have he : tags (target H) T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro f hf
    obtain ⟨g,hg,hf,rfl⟩ := mem_tags.mp hf
    exact Set.disjoint_left.mp hd hg hf
  simp only [h.restore_value,spent,he,card_empty,hw,Nat.sub_self,Nat.zero_mul,Nat.zero_add]

end Release

end QGCT.Gap.Library.Background
