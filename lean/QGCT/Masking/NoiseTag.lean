module

public import QGCT.Masking.NoiseCoupling

/-!
# A tag bit on a set with small intersections

Each point of a thin set is assigned one of the two tag values.
An arbitrary pair of assignments can be coupled on every fixed
sample except where distinct untagged inputs hit the set at once.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n d : ℕ} {f : BooleanFunction n}

def rest (x : BitString (n+1)) : BitString n := fun i => x i.succ

def push (b : Bool) (x : BitString n) : BitString (n+1) := Fin.cons b x

@[simp] theorem rest_push (b : Bool) (x : BitString n) : rest (push b x) = x := by
  funext i
  simp [rest,push]

@[simp] theorem push_zero (b : Bool) (x : BitString n) : push b x 0 = b := rfl

@[simp] theorem push_rest (x : BitString (n+1)) : push (x 0) (rest x) = x := by
  funext i
  cases i using Fin.cases <;> simp [push,rest]

theorem rest_shift (a x : BitString (n+1)) : rest (shift a x) = shift (rest a) (rest x) := rfl

def toggle (δ : BooleanFunction n) (a : BitString (n+1)) : BitString (n+1) :=
  push (a 0 ^^ δ (rest a)) (rest a)

theorem toggle_involutive (δ : BooleanFunction n) : Function.Involutive (toggle δ) := by
  intro a
  simp [toggle]

def tag (f h : BooleanFunction n) : BooleanFunction (n+1) :=
  fun x => f (rest x) && (x 0 ^^ h (rest x))

theorem align_one (f h g : BooleanFunction n) (S : Finset (BitString n)) :
    ∃ δ : BooleanFunction n, ∀ a ∉ collisions f S, ∀ x ∈ S, hits f a x →
      δ a = (h (shift a x) ^^ g (shift a x)) := by
  classical
  suffices ∀ a, ∃ b, a ∉ collisions f S → ∀ x ∈ S, hits f a x →
      b = (h (shift a x) ^^ g (shift a x)) by
    choose δ hδ using this
    exact ⟨δ,hδ⟩
  intro a
  by_cases he : ∃ y ∈ S, hits f a y
  · obtain ⟨y,hy,hh⟩ := he
    refine ⟨h (shift a y) ^^ g (shift a y),fun ha x hx hu => ?_⟩
    have hyx : y = x := by
      by_contra hn
      exact ha ((collisions_iff _ _ _).mpr ⟨x,hx,y,hy,hn,hu,hh⟩)
    rw [hyx]
  exact ⟨false,fun _ x hx hu => (he ⟨x,hx,hu⟩).elim⟩

theorem tag_coupling (f h g : BooleanFunction n) (S : Finset (BitString (n+1))) :
    variation (translates (tag f h)) (translates (tag f g)) S ≤
      4 * (#(collisions f (S.image rest)) : ℤ) := by
  let D := collisions f (S.image rest)
  let E := D.image (push false) ∪ D.image (push true)
  have he : #E ≤ #D + #D := (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  obtain ⟨δ,hδ⟩ := align_one f h g (S.image rest)
  apply (coupling ((toggle_involutive δ).toPerm _) E ?_).trans
  · change _ ≤ 4*(#D : ℤ)
    omega
  intro a ha x hx
  have hn : rest a ∉ D := by
    intro hh
    apply ha
    have he := mem_image_of_mem (push (a 0)) hh
    rw [push_rest] at he
    cases h : a 0
    · exact mem_union_left _ (by rw [h] at he;exact he)
    exact mem_union_right _ (by rw [h] at he;exact he)
  change tag f h (shift a x) = tag f g (shift (toggle δ a) x)
  have h0 : shift (toggle δ a) x 0 = (x 0 ^^ (a 0 ^^ δ (rest a))) := rfl
  have hr : rest (toggle δ a) = rest a := rest_push _ _
  rw [tag,tag,rest_shift,rest_shift,hr,h0]
  cases hv : f (shift (rest a) (rest x))
  · rfl
  rw [hδ (rest a) hn (rest x) (mem_image_of_mem rest hx) hv]
  simp [shift]

theorem Thin.tv (hf : Thin f) (h g : BooleanFunction n) (d : ℕ) :
    TVClose (tag f h) (tag f g) d ((2 * (d:ℝ) * ↑(d-1 : ℕ)) / 2^(n+1)) := by
  intro S hs
  have hl : #(S.image rest) ≤ d := card_image_le.trans hs
  have hh := (hf.card (S.image rest)).trans
    (Nat.mul_le_mul hl (Nat.sub_le_sub_right hl 1))
  have hv := (tag_coupling f h g S).trans (mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr hh) (by norm_num))
  rw [Noise.tv,div_le_div_iff₀ (by positivity) (by positivity)]
  have hb : (variation (translates (tag f h)) (translates (tag f g)) S : ℝ) ≤
      4 * ((d:ℝ) * ↑(d-1 : ℕ)) := by exact_mod_cast hv
  exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans (by apply le_of_eq; ring)

end Noise

end QGCT.Masking
