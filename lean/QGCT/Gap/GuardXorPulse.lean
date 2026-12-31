module

public import QGCT.Gap.GuardXorApex

/-!
# Positive and negative changes of the masking bit

With a single surviving NOT, the Boolean function vanishes
on both extremal rows of the old cube. All negative changes
must already occur at the inverter.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Toggle

open BooleanSemantics
open QGCT.Gap.PairTests.Isolation.Xor (orient)

variable {p : Program signature (r+1) k} {a : BitString r} {w : Wire (r+1)}
  {c : Bool} {x y : Wire r} {ρ : BitString r → BitString n}

namespace Apex

variable {u v z : Wire (r+1)} {s : BitString r}



def Pulse (b : Bool) (s : BitString r) (w : Wire (r+1)) :=
  w (Xor.pin false s) = b ∧ w (Xor.pin true s) = !b

theorem Pulse.live (h : Pulse c s w) : ¬Static w := by
  rintro ⟨b,rfl⟩
  simp [Pulse] at h
  exact (by decide : ∀ b c : Bool, b = c → b = !c → False) _ _ h.1 h.2

theorem Pulse.negative (h : Pulse true s w) : ¬Monotone w := by
  intro he
  have hh := he (pin_mono (Bool.false_le true) (le_refl s))
  rw [h.1,h.2] at hh
  exact (by decide : ¬true ≤ false) hh

theorem Pulse.up (h : Pulse false s w) (c : Bool) : w (Xor.pin c s) = c := by
  cases c
  · exact h.1
  exact h.2

theorem Pulse.down (h : Pulse true s w) (c : Bool) : w (Xor.pin c s) = !c := by
  cases c
  · exact h.1
  exact h.2

theorem adverse (ho : opposite c w) : w (Xor.pin c (corner r c)) = !c := by
  cases c
  · exact Bool.eq_true_of_not_eq_false ho
  exact Bool.eq_false_of_not_eq_true ho

theorem lifted (g : Wire r) (s : BitString r) : Pulse (g s) s (balancedLift g) := by
  simp [Pulse,Xor.pin]

theorem Lone.forced (H : Lone p z) (hw : w ∈ available interpretation p) (hh : Pulse true s w) :
    Pulse true s z := by
  by_contra hn
  have he : z (Xor.pin false s) ≤ z (Xor.pin true s) := by
    unfold Pulse at hn
    revert hn
    cases z (Xor.pin false s) <;> cases z (Xor.pin true s) <;> decide
  have h := H.compare (pin_mono (Bool.false_le true) (le_refl s)) he hw
  rw [hh.1,hh.2] at h
  exact (by decide : ¬true ≤ false) h

structure Anchors (p : Program signature (r+1) k) (z : Wire (r+1)) (g : Wire r)
    : Prop extends Lone p z where
  live : ∀ c, ¬Flat (Xor.pin c) z
  out : balancedLift g ∈ available interpretation p

theorem Anchors.endpoints (H : Anchors p z g) (c : Bool) : opposite c z :=
  H.toLone.edges (H.live c)

theorem Anchors.forced (H : Anchors p z g) (h : g s = true) : Pulse true s z :=
  H.toLone.forced H.out (by rw [← h]; exact lifted _ _)

theorem Anchors.vanish (H : Anchors p z g) (c : Bool) : g (corner r c) = false := by
  by_contra! hn
  have hh := H.forced (Bool.eq_true_of_not_eq_false hn)
  have he := H.toLone.mono
  cases c with
  | false =>
    have h : ∀ s, z (Xor.pin true s) = false := by
      intro s
      have hl := he (pin_mono (c:=true) le_rfl (above_corner s))
      simp only [Function.comp_apply,hh.2] at hl
      exact (by decide : ∀ a : Bool, (!(!true)) ≤ (!a) → a = false) _ hl
    exact H.live true (fun s => (h s).trans (h _).symm)
  | true =>
    have h : ∀ s, z (Xor.pin false s) = true := by
      intro s
      have hl := he (pin_mono (c:=false) le_rfl (below_corner s))
      simp only [Function.comp_apply,hh.1] at hl
      exact (by decide : ∀ a : Bool, (!a) ≤ (!true) → a = true) _ hl
    exact H.live false (fun s => (h s).trans (h _).symm)

theorem Anchors.positive (H : Anchors p z g) (c : Bool) :
    Pulse false (corner r c) (balancedLift g) := by
  simpa only [H.vanish] using lifted g (corner r c)

theorem Anchors.before (H : Anchors p z g) (h : g s = true) :
    Pulse false s (Bool.not ∘ z) := by
  have hh := H.forced h
  simp [Pulse,hh.1,hh.2]

theorem Anchors.before_live (H : Anchors p z g) (c : Bool) :
    ¬Flat (Xor.pin c) (Bool.not ∘ z) := by
  intro h
  apply H.live c
  intro s
  simpa using h s

end Apex


end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
