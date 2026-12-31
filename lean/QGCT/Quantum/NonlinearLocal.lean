module

public import QGCT.Quantum.NonlinearAmplify

/-!
# Recovering all observations after exempting a low-information collection of roots
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo
open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

variable {n m : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g q : Fin C.size} {w : Wire n C.size} {x y z : BitString n}

open scoped Classical

variable {J : Type} [Fintype J] {f : BooleanFunction n}
    {r h : ℕ} {x' y' : J → Bool} {S : Finset J}


variable {T : Test f J} {u : Wire n C.size}

variable {H : Finset (Fin C.size)} {B : Type} {θ : (J → Bool) → B}

/-- Exempt gates can be arbitrary if their root legends are already determined
by the common information. No condition is imposed on the decoding. -/
def Known (T : Test f J) (C : Circuit signature n 1) (H : Finset (Fin C.size))
    (θ : (J → Bool) → B) :=
  ∀ x y, θ x = θ y → ∀ g ∈ H, legend (T.signal C g) x = legend (T.signal C g) y

def Active (T : Test f J) (C : Circuit signature n 1) (H : Finset (Fin C.size))
    (w : Wire n C.size) :=
  root T C w = w ∧ w ∉ H.image Wire.gate

def localCode (T : Test f J) (C : Circuit signature n 1) (H : Finset (Fin C.size))
    (x : J → Bool) (w : Wire n C.size) : Symbol :=
  if Active T C H w then legend (trace T C w) x else default

lemma Known.decodes (h : Known T C H θ) : Describes (T.records C) θ
    (fun x v => localCode T C H x (owner T C v)) := by
  intro x y e v eq
  apply (root_tied T C (source C v)).read
  let w := owner T C v
  change legend (trace T C w) x = legend (trace T C w) y
  by_cases hw : w ∈ H.image Wire.gate
  · obtain ⟨g,hg,he⟩ := mem_image.mp hw
    rw [← he]
    exact h _ _ e g hg
  have ha : Active T C H w := ⟨root_fixed _ _ _,hw⟩
  change localCode T C H x w = localCode T C H y w at eq
  simpa only [localCode,ite_eq_left ha] using eq

lemma idle (hn : ¬Active T C H w) : influence (localCode T C H) w = 0 := by
  simp [influence,paid,localCode,hn]

lemma local_le (T : Test f J) (C : Circuit signature n 1) (H : Finset (Fin C.size)) (w) :
    influence (localCode T C H) w ≤ 4*weight (trace T C w) := by
  by_cases h : Active T C H w
  · apply le_trans _ (legend_weight (trace T C w))
    unfold weight influence
    refine sum_le_sum fun x _ => sum_le_sum fun i _ => ?_
    by_cases e : legend (trace T C w) (Echo.flip x i) = legend (trace T C w) x <;>
      simp [paid,localCode,h,e]
  rw [idle h]
  exact Nat.zero_le _

def genuine (T : Test f J) (C : Circuit signature n 1) := univ.filter (Genuine T C)

lemma no_charge (hg : g ∉ genuine T C \ H) : influence (localCode T C H) (.gate g) = 0 := by
  by_cases h : Active T C H (.gate g)
  · have hc : Constant (T.signal C g) := by
      by_contra hn
      have hfree : ¬Attaches T C (.gate g) := h.1 ▸ root_free T C (.gate g)
      exact hg (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,genuine_of_free hfree hn⟩,
        fun e => h.2 (mem_image_of_mem _ e)⟩)
    have hz : weight (trace T C (.gate g)) = 0 := by
      change weight (T.signal C g) = 0
      simp [weight,influence,paid]
      exact fun _ _ => hc _ _
    exact Nat.eq_zero_of_le_zero ((local_le T C H (.gate g)).trans (by rw [hz,mul_zero]))
  exact idle h


end QGCT.Quantum.Nonlinear
