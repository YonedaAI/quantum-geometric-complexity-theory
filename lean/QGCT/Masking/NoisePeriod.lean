module

public import QGCT.Masking.NoiseExponential

/-!
# Recovering the target from the translated comparison table

Allow arbitrary postprocessing of all translates. Ordinary recovery
is equivalent to preservation of every period. A readout respecting
the global output flip amounts to preserving periods and antiperiods.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n : ℕ} {f g : BooleanFunction n} {v : BitString n} {b : Bool}

def Symmetry (f : BooleanFunction n) (v : BitString n) (b : Bool) : Prop :=
  ∀ x, f (shift v x) = (f x ^^ b)

def Readout (f g : BooleanFunction n) : Prop :=
  ∃ p : (BitString n → Bool) → Bool, ∀ x, p (translates g x) = f x

def SignedReadout (f g : BooleanFunction n) : Prop :=
  ∃ p : (BitString n → Bool) → Bool, ∀ x b,
    p (fun a => translates g x a ^^ b) = (f x ^^ b)

theorem SignedReadout.readout (h : SignedReadout f g) : Readout f g := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun x => by simpa using hp x false⟩

theorem shift_assoc (v x y : BitString n) : shift v (shift x y) = shift (shift v x) y := by
  funext
  simp [shift]

@[simp] theorem shift_right_zero (v : BitString n) : shift v (origin n) = v := by
  rw [shift_comm,shift_origin]

@[simp] theorem shift_to_zero (v x : BitString n) : shift v x = origin n ↔ v = x := by
  constructor
  · intro he
    have hh := congrArg (shift x) he
    rw [shift_comm v x,shift_twice,shift_right_zero] at hh
    exact hh
  rintro rfl
  exact shift_self _

theorem Symmetry.rows (h : Symmetry g v b) (x a : BitString n) :
    translates g (shift v x) a = (translates g x a ^^ b) := by
  rw [translates,translates,← shift_assoc,h]

theorem collision {x y : BitString n} {b : Bool}
    (he : ∀ a, translates g x a = (translates g y a ^^ b)) :
    Symmetry g (shift x y) b := by
  intro z
  have hh := he (shift y z)
  rw [translates,translates,shift_twice,shift_assoc] at hh
  exact hh

theorem readout_iff :
    Readout f g ↔ ∀ v, Symmetry g v false → Symmetry f v false := by
  classical
  constructor
  · rintro ⟨p,hp⟩ v hv x
    have he : translates g (shift v x) = translates g x := by
      funext a
      rw [hv.rows,Bool.xor_false]
    rw [← hp,he,hp,Bool.xor_false]
  intro h
  refine ⟨fun u => decide (∃ y, translates g y = u ∧ f y = true),fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨y,he,hy⟩
    have hh := h _ (collision (x := x) (y := y) (fun a => by rw [he,Bool.xor_false])) y
    rw [← shift_assoc,shift_self,shift_right_zero,hy] at hh
    exact hh
  exact fun hx => ⟨x,rfl,hx⟩

theorem signedReadout_iff :
    SignedReadout f g ↔ ∀ v b, Symmetry g v b → Symmetry f v b := by
  classical
  constructor
  · rintro ⟨p,hp⟩ v b hv x
    have he : (fun a => translates g (shift v x) a ^^ false) =
        (fun a => translates g x a ^^ b) := by
      funext a
      rw [hv.rows,Bool.xor_false]
    have hh := hp (shift v x) false
    rw [he,hp,Bool.xor_false] at hh
    exact hh.symm
  intro h
  let p := fun u : BitString n → Bool => decide
    (∃ y c, (fun a => translates g y a ^^ c) = u ∧ (f y ^^ c) = true)
  refine ⟨p,fun x b => ?_⟩
  apply Bool.eq_iff_iff.mpr
  unfold p
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨y,c,he,hy⟩
    have hc (a) : translates g x a = (translates g y a ^^ (c ^^ b)) := by
      rw [← Bool.xor_assoc,congrFun he a]
      simp
    have hh := h _ _ (collision hc) y
    rw [← shift_assoc,shift_self,shift_right_zero,← Bool.xor_assoc,hy] at hh
    simp [hh]
  exact fun hx => ⟨x,b,rfl,hx⟩

end Noise

end QGCT.Masking
