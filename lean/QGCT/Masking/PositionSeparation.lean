module

public import QGCT.Masking.PositionCover
public import QGCT.Masking.PositionProfile
public import QGCT.Masking.ConditionedDerivative

/-!
# Separating translates or locating a small derivative

Extend each anchor by every single test point. If all the comparison
translates that differ on the full cube already differ on the anchor,
a compatible row there forces global equality up to translation.
A universal choice of anchors ensures that failure supplies a small
nonempty derivative support.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Conditioned

namespace Positions

variable {n h M L R : ℕ} {f g : BooleanFunction n}

def anchors (z : Fin M → Fin L → BitString n) : Family n :=
  univ.image fun p : Fin M × BitString n => insert p.2 (univ.image (z p.1))

theorem anchors_count (z : Fin M → Fin L → BitString n) :
    (anchors z).card ≤ M * 2^n := by
  refine card_image_le.trans ?_
  simp [BitString]

theorem anchors_width (z : Fin M → Fin L → BitString n) (D : Pool n) (hd : D ∈ anchors z) :
    D.card ≤ L+1 := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hd
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  exact card_image_le.trans (by simp)

theorem translate_or_small {z : Fin M → Fin L → BitString n}
    (hp : Profiles (anchors z) f g)
    (hh : ∃ j, ∀ u v, R ≤ (changes g u v).card → ∃ i, z j i ∈ changes g u v) :
    IsTranslate f g ∨ ∃ u v, (changes g u v).Nonempty ∧ (changes g u v).card < R := by
  obtain ⟨j,hj⟩ := hh
  have hr (x : BitString n) : ∃ b, f x = g (shift b x) ∧
      ∀ i, f (z j i) = g (shift b (z j i)) := by
    obtain ⟨b,hb⟩ := (hp (insert x (univ.image (z j)))
      (mem_image.mpr ⟨(j,x),mem_univ _,rfl⟩)).realized
    exact ⟨b,hb _ (mem_insert_self _ _),fun i => hb _ (mem_insert_of_mem (mem_image_of_mem _
      (mem_univ i)))⟩
  obtain ⟨u,_,hu⟩ := hr (origin n)
  by_cases he : f = g ∘ shift u
  · exact Or.inl ⟨u,he⟩
  obtain ⟨x,hx⟩ := Function.ne_iff.mp he
  obtain ⟨v,hv,hw⟩ := hr x
  refine Or.inr ⟨u,v,⟨x,?_⟩,lt_of_not_ge ?_⟩
  · rw [mem_changes,shift_comm x u,shift_comm x v,← hv]
    exact Ne.symm hx
  intro hR
  obtain ⟨i,hi⟩ := hj _ _ hR
  rw [mem_changes,shift_comm _ u,shift_comm _ v,← hu,← hw] at hi
  exact hi rfl

theorem universal_anchors (hh : h ≤ n) :
    ∃ F : Family n, F.card ≤ (2^n+1) * 2^n ∧
      (∀ D ∈ F, D.card ≤ 2^(n-h)*(2*n+1)+1) ∧
      ∀ f g, Profiles F f g → IsTranslate f g ∨
        ∃ u v, (changes g u v).Nonempty ∧ (changes g u v).card < 2^h := by
  let D (g : BooleanFunction n) (p : BitString n × BitString n) := changes g p.1 p.2
  have hR : Fintype.card (BitString n) ≤ 2^(n-h) * 2^h := by
    rw [← pow_add,Nat.sub_add_cancel hh]
    simp [BitString]
  have hI : Fintype.card (BitString n × BitString n) ≤ 2^(2*n) := by
    rw [two_mul,pow_add]
    simp [BitString]
  have hY : Fintype.card (BooleanFunction n) < 2^(2^n+1) := by
    simp [BooleanFunction,BitString]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨z,hz⟩ := universal_cover D (by positivity) hR hI hY
  refine ⟨anchors z,anchors_count z,anchors_width z,fun f g hp => translate_or_small hp ?_⟩
  obtain ⟨j,hj⟩ := hz g
  exact ⟨j,fun u v => hj (u,v)⟩

end Positions

end QGCT.Masking
