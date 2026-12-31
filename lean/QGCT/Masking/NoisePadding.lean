module

public import QGCT.Masking.NoiseCircuit

/-!
# Preserving the raw error bound at all larger widths

Extra coordinates must vanish for the table to accept. The enlarged
untagged support is still thin, so the absolute error in counts stays
the same even though the normalizing denominator increases.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments
open Cslib.Circuits.Boolean (interpretation)

namespace Noise

variable {n m : ℕ} {f : BooleanFunction n}

def fixed (p : ℕ) (f : BooleanFunction n) : BooleanFunction (n+p) :=
  fun x => f (front n p x) && decide (back n p x = origin p)

@[simp] theorem fixed_iff (p : ℕ) (f : BooleanFunction n) (x : BitString (n+p)) :
    fixed p f x = true ↔ f (front n p x) = true ∧ back n p x = origin p := by
  simp [fixed]

theorem Thin.fixed (hf : Thin f) (p : ℕ) : Thin (fixed p f) := by
  intro a ha
  let D := univ.filter fun x => Noise.fixed p f x = true ∧ Noise.fixed p f (shift a x) = true
  change #D ≤ 2
  have hm (x) (hx : x ∈ D) := (fixed_iff _ _ x).mp (mem_filter.mp hx).2.1
  have hi : Set.InjOn (front n p) ↑D := by
    intro x hx y hy he
    rw [← append_front_back x,he,(hm x hx).2,← (hm y hy).2,append_front_back]
  by_cases hd : D.Nonempty
  · obtain ⟨x,hx⟩ := hd
    have hh : shift (back n p a) (back n p x) = origin p :=
      ((fixed_iff _ _ _).mp (mem_filter.mp hx).2.2).2
    rw [(hm x hx).2,shift_comm,shift_origin] at hh
    have hn : front n p a ≠ origin n := by
      intro he
      apply ha
      rw [← append_front_back a,he,hh]
      exact append_front_back (n := n) (b := p) (origin (n+p))
    rw [← card_image_iff.mpr hi]
    apply le_trans _ (hf _ hn)
    apply card_le_card
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,(hm z hz).1,
      ((fixed_iff _ _ _).mp (mem_filter.mp hz).2.2).1⟩
  simp [not_nonempty_iff_eq_empty.mp hd]

def extendTag (p : ℕ) (f : BooleanFunction (n+1)) : BooleanFunction (n+p+1) :=
  fun x => f (push (x 0) (front n p (rest x))) && decide (back n p (rest x) = origin p)

theorem extendTag_injective (n p : ℕ) : Function.Injective (extendTag (n := n) p) := by
  intro u v he
  funext x
  simpa [extendTag] using congrFun he (push (x 0) (Fin.append (rest x) (origin p)))

theorem extendTag_eq (p : ℕ) (f h : BooleanFunction n) :
    extendTag p (tag f h) = tag (fixed p f) (h ∘ front n p) := by
  funext x
  simp [extendTag,tag,fixed,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

theorem extendTag_cost (p : ℕ) (f : BooleanFunction (n+1)) :
    size (extendTag p f) ≤ size f + (p*2+1) + 1 := by
  let pick : Fin (n+1) → Fin (n+p+1) := Fin.cons 0 (fun i => (Fin.castAdd p i).succ)
  let u : BooleanFunction (n+p+1) := fun x => f (push (x 0) (front n p (rest x)))
  have hu : size u ≤ size f := by
    have he : u = fun x => f (x ∘ pick) := by
      funext x
      apply congrArg f
      funext i
      cases i using Fin.cases <;> simp [pick,push,front,rest]
    rw [he]
    exact complexity_select f pick
  let v : BooleanFunction (n+p+1) := fun x => decide (back n p (rest x) = origin p)
  let neg (i : Fin p) : BooleanFunction (n+p+1) := fun x => !(back n p (rest x) i)
  have hh (i : Fin p) : Synthesis interpretation (inputs (n+p+1)) {neg i} 1 :=
    (Synthesis.of_mem (show (fun x : BitString (n+p+1) => back n p (rest x) i) ∈
      inputs (n+p+1) from ⟨(Fin.natAdd n i).succ,rfl⟩)).not
  have hv : size v ≤ p*2+1 := by
    have ht := Synthesis.forall_mem univ neg (fun _ => 1) (fun i _ => hh i)
    simpa [size,v,neg,origin,funext_iff] using ht.complexity_le
  exact (Boolean.complexity_and_le u v).trans (Nat.add_le_add_right (Nat.add_le_add hu hv) _)

end Noise

end QGCT.Masking
