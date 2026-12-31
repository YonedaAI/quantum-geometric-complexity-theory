module

public import QGCT.Masking.RigidityOrbit

/-!
# An addressing construction with one exceptional label

Use one address for each of the coordinate vectors and one address
for their sum. Several addresses may share a label after decoding.
Only outputs labeled by the sum are complemented. In a sample
of at most as many points as coordinates, at least one label is
absent. Flipping that missing coordinate matches the exceptional
output without changing the other sampled outputs.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Rigidity

open QGCT.Moments

variable {d p ℓ : ℕ} (tag : Option (Fin d) ↪ BitString p)

def vector (y : BitString p) (i : Fin d) : Bool :=
  decide (y = tag none ∨ y = tag (some i))

def readBit (y : BitString p) (z : BitString d) : Bool :=
  decide (chi (vector tag y) z = -1)

theorem readBit_sign (y : BitString p) (z : BitString d) :
    zs (readBit tag y z) = chi (vector tag y) z := by
  rcases sq_eq_one_iff.mp (chi_sq (vector tag y) z) with he|he <;> simp [readBit,he]

theorem readBit_shift (y : BitString p) (u z : BitString d) :
    readBit tag y (shift u z) = (readBit tag y z ^^ readBit tag y u) := by
  apply zs_injective
  rw [zs_xor,readBit_sign,readBit_sign,readBit_sign,chi_shift,mul_comm]

@[simp] theorem readBit_zero (y : BitString p) :
    readBit tag y (fun _ => false) = false := by simp [readBit]

@[simp] theorem readBit_coordinate (i : Fin d) (z : BitString d) :
    readBit tag (tag (some i)) z = z i := by
  apply zs_injective
  rw [readBit_sign,chi,prod_eq_single i]
  · simp [vector]
  · intro j _ hn
    simp [vector,Ne.symm hn]
  · simp

theorem readBit_missing (y : BitString p) (h : ∀ j, y ≠ tag j) (z : BitString d) :
    readBit tag y z = false := by
  apply zs_injective
  rw [readBit_sign]
  simp [chi,vector,h]

def offset (j : Option (Fin d)) (i : Fin d) : Bool := decide (j = some i)

theorem readBit_offset (y : BitString p) (j : Option (Fin d)) (h : y ≠ tag j) :
    readBit tag y (offset j) = decide (y = tag none) := by
  cases j with
  | none =>
    have he : offset (d := d) none = fun _ => false := by funext; simp [offset]
    simp [he,h]
  | some i =>
    apply zs_injective
    rw [readBit_sign,chi,prod_eq_single i]
    · simp [vector,offset,h]
    · intro l _ hn
      simp [offset,Ne.symm hn]
    · simp

variable (decode : BitString p → BitString p)

def address (x : BitString (d+p)) := readBit tag (decode (back d p x)) (front d p x)

def exceptional (x : BitString (d+p)) := address tag decode x ^^ decide (decode (back d p x) = tag none)

theorem missing_label (xs : Fin ℓ → BitString p) (hl : ℓ ≤ d) :
    ∃ j : Option (Fin d), ∀ i, xs i ≠ tag j := by
  by_contra! he
  let s := univ.image xs
  have hs : s.card ≤ d := card_image_le.trans (by simpa using hl : #(univ : Finset (Fin ℓ)) ≤ d)
  have ht : univ.image tag ⊆ s := by
    rintro _ hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi⟩ := he j
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  have hc := (card_le_card ht).trans hs
  rw [card_image_of_injective _ tag.injective,card_univ,Fintype.card_option,Fintype.card_fin] at hc
  omega

theorem address_match : SampleAgreement (exceptional tag decode) (address tag decode) d := by
  intro ℓ hl xs
  choose j hj using fun y : BitString p => missing_label tag (fun i => decode (shift y (back d p (xs i)))) hl
  let e (a : BitString (d+p)) :=
    Fin.append (shift (offset (j (back d p a))) (front d p a)) (back d p a)
  have hi : Function.Involutive e := by
    intro a
    have he (b u : BitString d) : shift u (shift u b) = b := by funext; simp [shift]
    simp only [e,back_append,front_append,he,append_front_back]
  refine ⟨hi.toPerm _,hi,fun a i => ?_⟩
  let y := shift (back d p a) (back d p (xs i))
  let z := shift (front d p a) (front d p (xs i))
  let u := offset (j (back d p a))
  have he1 : front d p (shift (e a) (xs i)) = shift u z := by
    change shift (front d p (e a)) (front d p (xs i)) = _
    rw [show front d p (e a) = shift u (front d p a) from front_append _ _]
    funext
    simp [shift,z]
  have he2 : back d p (shift (e a) (xs i)) = y := by
    change shift (back d p (e a)) (back d p (xs i)) = _
    rw [show back d p (e a) = back d p a from back_append _ _]
  change (readBit tag (decode y) z ^^ decide (decode y = tag none)) =
    readBit tag (decode (back d p (shift (e a) (xs i)))) (front d p (shift (e a) (xs i)))
  rw [he1,he2,readBit_shift tag (decode y) u z]
  exact congrArg (fun v => readBit tag (decode y) z ^^ v) (readBit_offset tag (decode y) _ (hj (back d p a) i)).symm

theorem variant_constraint {a : BitString (d+p)} {b : Bool}
    (h : exceptional tag decode = Variant (address tag decode) a b) (y : BitString p) :
    decide (decode y = tag none) = (readBit tag (decode y) (front d p a) ^^ b) := by
  have he (z : BitString d) : (readBit tag (decode y) z ^^ decide (decode y = tag none)) =
      (readBit tag (decode (shift (back d p a) y)) (shift (front d p a) z) ^^ b) := by
    have hh := congrFun h (Fin.append z y)
    have hf (x : BitString (d+p)) : front d p (shift a x) = shift (front d p a) (front d p x) := rfl
    have hb (x : BitString (d+p)) : back d p (shift a x) = shift (back d p a) (back d p x) := rfl
    simpa only [exceptional,address,Variant,hf,hb,front_append,back_append] using hh
  have h0 : decide (decode y = tag none) = (readBit tag (decode (shift (back d p a) y)) (front d p a) ^^ b) := by
    have hz : shift (front d p a) (fun _ => false) = front d p a := by funext; simp [shift]
    simpa [hz] using he (fun _ => false)
  have hv (z : BitString d) : readBit tag (decode y) z = readBit tag (decode (shift (back d p a) y)) z := by
    have hh := he z
    rw [h0,readBit_shift tag _ (front d p a) z,Bool.xor_assoc] at hh
    exact Bool.xor_left_inj.mp hh
  rw [hv]
  exact h0

theorem exceptional_not_translation (ht : ∀ j, decode (tag j) = tag j) (a : BitString (d+p)) :
    exceptional tag decode ≠ Variant (address tag decode) a false := by
  intro h
  have hz : front d p a = fun _ => false := by
    funext i
    simpa [ht] using (variant_constraint tag decode h (tag (some i))).symm
  have he := variant_constraint tag decode h (tag none)
  simp [ht,hz] at he

theorem exceptional_not_signed (ht : ∀ j, decode (tag j) = tag j)
    {y : BitString p} (hy : ∀ j, decode y ≠ tag j) :
    ¬ SignedTranslate (exceptional tag decode) (address tag decode) := by
  rintro ⟨a,b,h⟩
  have hb := variant_constraint tag decode h y
  rw [readBit_missing tag (decode y) hy] at hb
  have he : b = false := by simpa [hy] using hb.symm
  subst b
  exact exceptional_not_translation tag decode ht a h

end Rigidity

end QGCT.Masking
