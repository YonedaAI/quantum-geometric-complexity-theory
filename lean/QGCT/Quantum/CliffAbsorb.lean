module

public import QGCT.Quantum.CliffSlots

/-!
# A Boolean absorption at the terminal pays one more gate
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i : Fin n} {x y : BitString n} {g h q u v : Fin C.size} {w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ} {U V L M : Finset (Fin C.size)}
    {r : Fin C.size} {B : Finset (Fin C.size)} {W : Finset (Fin C.size)}
    {F : Finset (Fin C.size)}

open scoped Classical

private lemma shortcut_value (b c x y : Bool) :
    operation b x (operation c x y) = if b = c then operation c x y else x := by
  cases b <;> cases c <;> cases x <;> cases y <;> rfl

/-- A neutral setting copies the shortcut source. The terminal
then equals one of its own operands by idempotence or absorption. -/
lemma Rules.absorb {d' : Bool} (a : D.Rules P X Y) (hg : D.Pair g b (.input i) (.gate q))
    (hu : D.Pair u c (.gate g) w) (hv : D.Pair v d' (.gate q) (.gate u))
    (hi : i ∈ S) : D.Saved P S (!b) v := by
  have he := Holds.join (D.raw P (!b) hi) ((hg.value a S (!b)).join
    ((hu.value a S (!b)).join (hv.value a S (!b))))
  have h : D.Holds P S (!b) 3 (fun x => sig C v x =
      if d' = c then traceAt C x (.gate u) else traceAt C x (.gate q)) := by
    apply he.map
    rintro x ⟨hi,hg,hu,hv⟩
    rw [hi,merge_passes] at hg
    change traceAt C x (.gate g) = _ at hg
    rw [hg] at hu
    change traceAt C x (.gate u) = _ at hu
    rw [hv,hu,shortcut_value]
  by_cases hdc : d' = c
  · simp only [ite_eq_left hdc] at h
    exact Saved.copy hv.right h (by decide)
  simp only [ite_eq_right hdc] at h
  exact Saved.copy hv.left h (by decide)

namespace Elbow

variable (a : D.Elbow k P X Y T U V F v q u g h S b L M B W)

include a

lemma bypass_bit : ∃ i ∈ S, D.Pair g b (.input i) (.gate q) := by
  obtain ⟨i,hi,_,hp⟩ := a.colors.value _ a.chosen
  obtain ⟨_,ht⟩ := a.two (safe_front (a.direct a.hg)).clear.mass hp.left a.bypass (by simp)
  rw [ht.bit hp] at ht
  exact ⟨i,hi,ht⟩

lemma fourth (hi : i ∈ S) (hp : D.Pair g b (.input i) (.gate q)) :
    v ∈ D.paid (8*P) Y {i} (!b) := by
  obtain ⟨r,hr⟩ := twins_of_double (a.colors.selected hi) hp.left
  obtain ⟨w,hu⟩ := a.successor (mem_sdiff.mp (a.colors.selected hi)).1 hr hp a.alone
  obtain ⟨_,hv⟩ := a.two (a.clear a.last).mass a.e₁ a.e₂ (fun e => a.ne (Wire.gate.inj e.symm))
  exact (a.colors.grade.absorb hp hu hv (mem_singleton_self i)).mem (a.clear a.last)

end Elbow

end QGCT.Quantum.Residual.Frame
