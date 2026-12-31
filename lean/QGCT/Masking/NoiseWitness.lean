module

public import QGCT.Masking.NoiseCompress

/-!
# An optimal support guarantee for a product of translates

Take one representative from each of k different pairs under the
nonzero period. At most k factors force a negative sign at all of
them. Periodicity doubles the number of guaranteed negative signs.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Noise

variable {n k : ℕ} {v : BitString n} {s : BitString n → ℤ}

theorem disjoint_pairs (hv : v ≠ origin n) (hk : 2*k ≤ 2^n) :
    ∃ L : Finset (BitString n), #L = k ∧ Disjoint L (L.image (shift v)) := by
  obtain ⟨i,hi⟩ : ∃ i, v i = true := by
    by_contra! hn
    exact hv (by funext i; simp [origin,hn])
  let H := univ.filter fun a : BitString n => a i = false
  have hh : #H = #{a : BitString n | ¬ a i = false} := by
    apply card_equiv (translate v)
    intro a
    simp [H,shift,hi]
  have hcount : #H + #H = 2^n := by
    conv_lhs => rhs; rw [hh]
    simpa [H,BitString] using card_filter_add_card_filter_not (s := univ)
      (fun a : BitString n => a i = false)
  obtain ⟨L,hl,hc⟩ := exists_subset_card_eq (s := H) (n := k) (by omega)
  refine ⟨L,hc,disjoint_left.mpr fun x hx hy => ?_⟩
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  have he := (mem_filter.mp (hl hx)).2
  simp [shift,hi,(mem_filter.mp (hl hy')).2] at he

theorem sum_penalty (hs : ∀ x, s x * s x = 1)
    (L : Finset (BitString n)) (hL : ∀ x ∈ L, s x = -1) :
    ∑ a, s a ≤ (2:ℤ)^n - 2 * #L := by
  have hh (a : BitString n) : s a ≤ 1 - 2*(if a ∈ L then (1:ℤ) else 0) := by
    split
    · rw [hL _ ‹_›]
      norm_num
    rcases (sq_eq_one_iff.mp (by rw [sq,hs] : s a ^ 2 = 1)) with h|h <;> omega
  apply (sum_le_sum (s := univ) (fun x _ => hh x)).trans
  rw [sum_sub_distrib,← mul_sum,sum_boole]
  simp [BitString]

theorem amplify_full (hv : v ≠ origin n) (hp : ∀ x, s (shift v x) = s x)
    (hs : ∀ x, s x * s x = 1) (hn : ∃ x, s x ≠ 1) (hk : 2*k ≤ 2^n) :
    ∃ m ≤ k, ∃ xs : Fin m → BitString n, ∑ a, experiment s xs a ≤ (2:ℤ)^n - 4*k := by
  obtain ⟨L,hL,hd⟩ := disjoint_pairs hv hk
  obtain ⟨m,hm,xs,hx⟩ := prescribe hs hn L
  have hi : Function.Injective (shift v) := (translate v).injective
  have he : #(L ∪ L.image (shift v)) = k+k := by
    rw [card_union_of_disjoint hd,card_image_of_injective _ hi,hL]
  refine ⟨m,hm.trans hL.le,xs,?_⟩
  apply (sum_penalty (experiment_sq hs xs) (L ∪ L.image (shift v)) ?_).trans
  · rw [he]
    push_cast
    linarith
  intro a ha
  rcases mem_union.mp ha with h|h
  · exact hx a h
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h
  simpa only [experiment,← shift_assoc,hp] using hx b hb

end Noise

end QGCT.Masking
