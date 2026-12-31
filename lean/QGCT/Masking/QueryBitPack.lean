module

public import QGCT.Masking.QueryBitReadout
public import QGCT.Masking.QueryFaces

/-!
# Packing disjoint translates of one labelled list

Repeated entries are allowed. Distinct translates in the packing have
disjoint supports. A common translation of the entire packing can
control the average overlap with any prescribed set of free addresses.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Binary

variable {n m : ℕ} {z : Fin m → BitString n} {R : Finset (BitString n)}

/-- Only collisions between distinct translated copies are forbidden. -/
def Packed (z : Fin m → BitString n) (R : Finset (BitString n)) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, ∀ i j, shift a (z i) = shift b (z j) → a = b

theorem packing (z : Fin m → BitString n) (hm : 0 < m) :
    ∃ R : Finset (BitString n), Packed z R ∧ 2^n ≤ #R*m^2 := by
  let F : Finset (Finset (BitString n)) := {S | Packed z S}
  obtain ⟨R,hR,hmax⟩ := exists_max_image F card ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Packed]⟩⟩
  have hp : Packed z R := (mem_filter.mp hR).2
  have hc (a : BitString n) : ∃ b ∈ R, ∃ i j, shift a (z i) = shift b (z j) := by
    by_cases ha : a ∈ R
    · exact ⟨a,ha,⟨0,hm⟩,⟨0,hm⟩,rfl⟩
    by_contra! hn
    have hu : Packed z (insert a R) := by
      intro x hx y hy i j he
      rcases mem_insert.mp hx with hxa|hxr <;> rcases mem_insert.mp hy with hya|hyr
      · exact hxa.trans hya.symm
      · subst x; exact (hn _ hyr i j he).elim
      · subst y; exact (hn _ hxr j i he.symm).elim
      exact hp _ hxr _ hyr _ _ he
    exact (Nat.not_succ_le_self #R) ((card_insert_of_notMem ha).symm.le.trans
      (hmax _ (mem_filter.mpr ⟨mem_univ _,hu⟩)))
  let u : R × Fin m × Fin m → BitString n :=
    fun x => shift (z x.2.1) (shift x.1.val (z x.2.2))
  have hs : Function.Surjective u := by
    intro a
    obtain ⟨b,hb,i,j,he⟩ := hc a
    exact ⟨(⟨b,hb⟩,i,j),by simp only [u,← he,shift_comm a,shift_twice]⟩
  refine ⟨R,hp,?_⟩
  simpa [rows,sq] using Fintype.card_le_of_surjective u hs

theorem Packed.move (h : Packed z R) (v : BitString n) : Packed z (R.image (shift v)) := by
  intro a ha b hb i j he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  rw [← Noise.shift_assoc,← Noise.shift_assoc] at he
  exact congrArg (shift v) (h _ hx _ hy _ _ ((Rigidity.translate v).injective he))

def polarity (S : Finset (BitString n)) (x : BitString n) : ℝ :=
  if x ∈ S then -1 else 1

theorem polarity_sum (S : Finset (BitString n)) (x : BitString n) :
    ∑ v, polarity S (shift v x) = (2:ℝ)^n - 2*#S := by
  have he (y) : polarity S y = 1 - 2*(if y ∈ S then (1:ℝ) else 0) := by
    by_cases h : y ∈ S <;> norm_num [polarity,h]
  rw [show (∑ v, polarity S (shift v x)) = ∑ v, polarity S v from
    Fintype.sum_equiv (Rigidity.translate x) _ _ (fun v => congrArg _ (shift_comm v x))]
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,sum_boole]
  simp

theorem balanced_pack (z : Fin m → BitString n) (hm : 0 < m) (S : Finset (BitString n)) :
    ∃ R : Finset (BitString n), Packed z R ∧ 2^n ≤ #R*m^2 ∧
      (#R:ℝ) * m * ((2:ℝ)^n - 2*#S) ≤
        2^n * ∑ a ∈ R, ∑ i, polarity S (shift a (z i)) := by
  obtain ⟨R,hp,hr⟩ := packing z hm
  let scores := fun v => ∑ a ∈ R, ∑ i, polarity S (shift (shift v a) (z i))
  have he : ∑ v, scores v = (#R:ℝ) * m * ((2:ℝ)^n - 2*#S) := by
    unfold scores
    rw [sum_comm]
    simp_rw [← Noise.shift_assoc,sum_comm (s := univ) (t := univ) (f := fun v i =>
      polarity S (shift v (shift _ (z i)))),polarity_sum]
    simp [mul_assoc,mul_sub]
  obtain ⟨v,_,hv⟩ := exists_max_image univ scores univ_nonempty
  have hi : Function.Injective (shift v) := (Rigidity.translate v).injective
  refine ⟨_,hp.move v,by rwa [card_image_of_injective _ hi],?_⟩
  rw [card_image_of_injective _ hi,sum_image hi.injOn,← he]
  exact (sum_le_sum hv).trans_eq (by simp [scores])

end Coherent.Binary

end QGCT.Masking
