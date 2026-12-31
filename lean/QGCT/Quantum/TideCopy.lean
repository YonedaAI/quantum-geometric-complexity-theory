module

public import QGCT.Quantum.TideDelay

/-!
# Projection through a complementary comparison
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k e P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {w : Wire n C.size} {c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical


namespace PairedCut

variable {J : Finset (D.PairedCut k e)} {a b : D.PairedCut k e}

lemma force (a : D.PairedCut k e) (px : π x) (hx : Fixed x D.z a.pins)
    (hi : x a.pivot = a.bit) : sig C a.outer x = a.bit := by
  rw [a.main.equation px (screenPins_gate hx a.outer_mem),
    show traceAt C x (.input a.pivot) = a.bit from hi,merge_forces]

/-- Projecting one coordinate over the full two-coordinate square
prevents any loss at its exterior reader when the control is set. -/
theorem copy (a : D.PairedCut k e) (hx : Fixed x D.z a.pins)
    (hb : x a.mate = a.bit)
    (hp : ∀ y, Varies x y a.labels → π y ∧ sig C D.out y = y a.pivot) :
    sig C a.outer x = x a.pivot := by
  obtain ⟨px,hx'⟩ := hp x (fun _ _ => rfl)
  by_cases hi : x a.pivot = a.bit
  · exact (a.force px hx hi).trans hi.symm
  have hcomp : x a.mate = !x a.pivot := hb.trans (by
    cases h : x a.pivot <;> cases h' : a.bit <;> simp_all)
  let J : Finset _ := {a}
  have ht : Packed J := by simp [Packed,J]
  have hs : rawSet J = a.labels := by simp [rawSet,J]
  have h₁ : ∀ b ∈ J, Fixed x D.z b.pins := by simpa [J] using hx
  have h₂ : ∀ b ∈ J, x b.mate = !x b.pivot := by simpa [J] using hcomp
  let y := Function.update x a.pivot a.bit
  have hy : Varies x y (pivots J) := by
    intro j hj
    exact (Function.update_of_ne (by simpa [pivots,J] using hj : j ≠ a.pivot) _ _).symm
  have hy' (z) (hz : Varies y z (mates J)) : Varies x z a.labels := hs ▸ combined hy hz
  obtain ⟨z,hz,hc⟩ := ht.correct h₁ hy (fun _ h => (hp _ (hy' _ h)).1)
  obtain ⟨pz,hz'⟩ := hp _ (hy' _ hz)
  have hj : z a.pivot = a.bit :=
    (hz _ (by simp [mates,J,a.different])).symm.trans (Function.update_self _ _ _)
  have ho : D.out ∉ interiors J := by simpa [interiors,J] using a.out
  have hne : sig C D.out x ≠ sig C D.out z := by rw [hx',hz',hj];exact hi
  obtain ⟨b,hm,_,hne'⟩ := ht.delay px pz h₁ (combined hy hz) h₂ hc D.keep ho hne
  have he : b = a := mem_singleton.mp hm
  subst b
  have hf := a.force pz (screenPins_move hx raw_active (combined hy hz)) hj
  rw [hf] at hne'
  exact (show ∀ r s t : Bool, r ≠ t → s ≠ t → r = s by decide) _ _ _ hne' hi

end PairedCut

end QGCT.Quantum.Residual.Frame
