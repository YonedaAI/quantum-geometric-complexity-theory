module

public import QGCT.Quantum.CrestPartner
public import QGCT.Quantum.CrestInstall

/-!
# Fixing the secondary operand during a transmission
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon

variable {m k t l P : ℕ} {C : Circuit signature (m*m) 1}
    {i j : Fin (m*m)} {L S X T : Finset (Fin (m*m))} {g h : Fin C.size}
    {H F : Finset (Fin m)} {x y : BitString (m*m)}
    {π : BitString (m*m) → Prop} {f : Fin (m*m) → Fin C.size}

open scoped Classical

variable {D : Frame C (allowed F) π}

theorem Port.send_partner (a : D.Port k i g) (hne : a.partner ≠ a.wire) (R : Marks F l)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hi : i ∈ eligible H) (hl : D.Routes k f L)
    (ht : ∀ j ∈ L, g < f j)
    (hx : Added π H R L D.pathLocks D.z x)
    (hy : Fixed x D.z (D.chargesFor H R i)) :
    traceAt C x a.partner = !a.bit := by
  obtain ⟨U,hu,hz,hm⟩ := hx.2 (fun _ h => hy _ (mem_union_right _ h))
  obtain ⟨y,v,py,pv,hxy,hyv,hf⟩ := hm _ hi (fun _ h =>
    hy _ (mem_union_left _ (mem_union_right _ h)))
  have hh : D.Routes k f U := fun _ h => hl _ (hu h)
  have h₁ : Fixed x D.z (D.pathLocks i) := fun _ h =>
    hy _ (mem_union_left _ (mem_union_left _ h))
  have h₂ : Fixed y D.z (D.pathLocks i) := fun u h =>
    (hxy _ (fun e => disjoint_left.mp (D.path_free _) h (hh.sub e))).symm.trans (h₁ _ h)
  exact (a.late_partner hh (fun _ h => ht _ (hu h)) hx.1 py hxy hz).trans
    (a.partner_neutral hne py pv h₂ hyv (D.out_change hc hf))

end QGCT.Quantum.Residual.Frame
