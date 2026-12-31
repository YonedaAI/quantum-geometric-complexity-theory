module

public import QGCT.Masking.RigidityDensity

/-!
# Prescribing the acceptance count below half the cube

Keep every required label and send a chosen set of additional addresses
to the label for the all-ones vector. Each active address contributes
exactly half of its input fiber to the acceptance set.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Rigidity

variable {d p r : ℕ} (tag : Option (Fin d) ↪ BitString p)

theorem readBit_sum_tag (hd : 1 ≤ d) (j : Option (Fin d)) :
    ∑ z, zs (readBit tag (tag j) z) = 0 := by
  have hn : vector tag (tag j) ≠ fun _ => false := by
    intro h
    cases j with
    | none => simpa [vector] using congrFun h ⟨0,hd⟩
    | some i => simpa [vector] using congrFun h i
  have he := orthogonality (vector tag (tag j)) (fun _ => false)
  have hz (z : BitString d) : chi (fun _ => false) z = 1 := by rw [chi_comm,chi_origin]
  simpa only [readBit_sign,hz,mul_one,ite_eq_right hn] using he

def assign (S : Finset (BitString p)) (y : BitString p) : BitString p :=
  if y ∈ S ∧ y ∉ univ.image tag then tag none else y

@[simp] theorem assign_tag (S : Finset (BitString p)) (j : Option (Fin d)) :
    assign tag S (tag j) = tag j := by
  simp [assign]

theorem assigned_sum (hd : 1 ≤ d) (S : Finset (BitString p)) (hs : univ.image tag ⊆ S)
    (y : BitString p) :
    ∑ z, zs (readBit tag (assign tag S y) z) =
      (2 : ℤ)^d - 2^d * (if y ∈ S then 1 else 0) := by
  by_cases hy : y ∈ S
  · have hj : ∃ j, assign tag S y = tag j := by
      by_cases ht : y ∈ univ.image tag
      · obtain ⟨j,_,rfl⟩ := mem_image.mp ht
        exact ⟨j,assign_tag tag S j⟩
      exact ⟨none,ite_eq_left ⟨hy,ht⟩⟩
    obtain ⟨j,hj⟩ := hj
    rw [hj,readBit_sum_tag tag hd]
    simp [hy]
  have hmiss (j : Option (Fin d)) : y ≠ tag j := by
    rintro rfl
    exact hy (hs (mem_image_of_mem _ (mem_univ _)))
  rw [show assign tag S y = y by simp [assign,hy]]
  simp [readBit_missing tag y hmiss,hy,BitString]

theorem assigned_count (hd : 1 ≤ d) (S : Finset (BitString p)) (hs : univ.image tag ⊆ S) :
    Phase.count (address tag (assign tag S)) = 2^(d-1) * S.card := by
  let e : BitString (d+p) ≃ BitString d × BitString p :=
    ⟨fun x => (front d p x,back d p x), fun u => Fin.append u.1 u.2,append_front_back,
      fun u => by simp⟩
  have he : ∑ x, zs (address tag (assign tag S) x) =
      ∑ u : BitString d × BitString p, zs (readBit tag (assign tag S u.2) u.1) :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [sign_sum,Fintype.sum_prod_type,sum_comm] at he
  simp only [assigned_sum tag hd S hs,sum_sub_distrib, ← mul_sum,sum_const,nsmul_eq_mul,
    card_univ,BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    sum_boole,filter_mem_eq_inter,univ_inter] at he
  push_cast at he
  rw [pow_add,show (2 : ℤ)^d = 2 * 2^(d-1) by rw [← pow_succ',Nat.sub_add_cancel hd]] at he
  apply Nat.cast_injective (R := ℤ)
  push_cast
  linarith only [he]

theorem assigned_exists (hd : 1 ≤ d) (hl : d+1 ≤ r) (hu : r ≤ 2^p) :
    ∃ f g : BooleanFunction (d+p), Phase.count f = 2^(d-1)*r ∧
      Phase.count g = 2^(d-1)*r ∧ SampleAgreement f g d ∧ ¬ IsTranslate f g := by
  have hc : r ≤ Fintype.card (BitString p) := by simpa [BitString] using hu
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option (Fin d)) ≤ Fintype.card (BitString p) by
      simpa using hl.trans hc)
  have ht : (univ.image tag).card ≤ r := by
    simpa [card_image_of_injective _ tag.injective] using hl
  obtain ⟨S,hs,hcard⟩ := exists_superset_card_eq ht hc
  have ha := address_match tag (assign tag S)
  have he := (assigned_count tag hd S hs).trans (congrArg (2^(d-1) * ·) hcard)
  refine ⟨_,_,(ha.agreement.count_eq hd).trans he,he,ha,?_⟩
  rintro ⟨a,h⟩
  apply exceptional_not_translation tag (assign tag S) (assign_tag tag S) a
  rw [h]
  funext x
  simp [QGCT.Moments.Variant]

end Rigidity

end QGCT.Masking
