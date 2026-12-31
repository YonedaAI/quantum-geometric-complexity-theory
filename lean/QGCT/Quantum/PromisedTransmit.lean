module

public import QGCT.Quantum.PromisedClean

/-!
# Promoting available binary gates on one rich promise

Reserve late controls for an early group of single readers. Its
markers transmit simultaneously on the enabled assignments. The
same charge counts gains, fixed gates, unary gates and these markers.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Promised

open QGCT.BooleanSemantics QGCT.Quantum.Scope QGCT.Quantum.Guard
open QGCT.Quantum.Guard.Chart QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut

variable {m k : ℕ} {C : Circuit signature (m*m) 1} {P : BitString (m*m) → Prop}
  {z : BitString (m*m)} {T : Finset (Fin (m*m))} {H : Finset (Fin C.size)}

open QGCT.Quantum.Localize QGCT.Quantum.Frontier

variable {A : Finset (Gain C (arcInputs m))} {g : Fin C.size}

open QGCT.Quantum.Shield

lemma always (hm : 12*depth k+30 ≤ m) :
    Rich (m:=m) (fun _ => True) (depth k) := by
  intro f hf
  have he : f = directedHamiltonian m := funext fun x => hf x trivial
  rw [he]
  have hp := Shield.restricted (m:=m) (k:=depth k) ∅ (fun _ => false)
    (by simpa [vertices])
  have h0 : Shield.problem (m:=m) ∅ (fun _ => false) = directedHamiltonian m := by
    funext x
    rw [Shield.problem,show mix ∅ (fun _ => false) x = x by funext; simp [mix]]
  simpa [Shield.free,h0] using hp

lemma enabled {W L : Finset (Fin (m*m))} (c : BitString (m*m))
    (hW : W ⊆ arcInputs m) (hl : Bridge.Room (vertices W) L (Bridge.capacity (depth k))) :
    Rich (Bridge.Enabled W L c) (depth k) := by
  intro f hf
  let z : BitString (m*m) := fun _ => false
  have hfaith : Bridge.Faithful f ∅ z W L c := by
    intro x hx
    have hm' : mix ∅ z x = x := by funext; simp [mix]
    rw [problem,hm']
    rw [hm'] at hx
    exact hf x hx
  have hpan := hfaith.panels_in (by simpa [Shield.free] using hW) (vertices_internal _)
    (empty_subset _) hl
  simpa [Shield.free] using hpan

lemma binary {o : Op} (h : 2 ≤ signature.Arity o) : Bridge.Binary o := by
  cases o <;> simp [Bridge.Binary] <;> contradiction

def reserveCount (k : ℕ) := Bridge.capacity (depth k)
def slack (k m : ℕ) := (16*reserveCount k+8)*m+1

theorem simultaneous (h : Pack A) (hk : 0 < k) (hm : 12*depth k+30 ≤ m)
    (hm' : Localize.margin k ≤ m-1) (hv : 21*(reserveCount k+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    ∃ q, (clean A).card ≤ 5*q+slack k m ∧
      3*k*(m*(m-1))+k*(A.card+(extra A).card+(leftovers A).card+q) ≤
        (k+55512)*C.size+196*(m*(m-1)) := by
  let S := clean A
  by_cases hd : (8*reserveCount k+4)*m < S.card
  · have hs : 1 < S.card :=
      lt_trans (lt_of_lt_of_le (show 1 < 1*2 from by decide)
        (Nat.mul_le_mul (by omega) (by omega))) hd
    have hS : S ⊆ arcInputs m := (clean_sub A).trans (filter_subset _ _)
    have hr : Resilient (directedHamiltonian m) S 1 :=
      fun i hi => hamiltonian_resilient (by omega) i (hS hi)
    obtain ⟨o,ho⟩ := Unbranched.output_gate hc hr hs
    obtain ⟨R⟩ := readers_exist hc hr hs (fun _ hi => (mem_filter.mp (clean_sub A hi)).2)
    have hi := R.marker_injective hc hr hs
    obtain ⟨W,hW,hw,L,hL,ht,hl⟩ := Localize.select R hi hS hv hd
    have hp := enabled (k:=k) (Bridge.defaultBit R) (hW.trans hS) hl
    let gate (i : ↥W) := R.marker ⟨i.val,hW i.property⟩
    have hinj : Function.Injective gate :=
      fun _ _ he => Subtype.ext (congrArg (Subtype.val : ↥S → Fin (m*m)) (hi he))
    refine ⟨(univ.image gate).card,?_,combine h hk hm hm' hc hp _ ?_⟩
    · rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe]
      unfold slack
      simpa only [← add_assoc] using hw
    intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    let t : ↥S := ⟨i.val,hW i.property⟩
    have he : Reads C i.val (R.marker t) := by
      have hh := slot_in (C:=C) (R.slot t)
      rw [R.source] at hh
      exact hh
    have ha := available (hW i.property) he
    exact ⟨ha,i.val,fun x hx => Bridge.transmits hc R t (by simp [ho])
      (binary ha.2) hL (ht _ i.property) x (hx _ i.property)⟩
  refine ⟨0,?_,combine h hk hm hm' hc (always hm) ∅ (by simp)⟩
  change S.card ≤ _
  unfold slack
  exact (le_of_not_gt hd).trans (le_trans (Nat.mul_le_mul_right m
    (show 8*reserveCount k+4 ≤ 16*reserveCount k+8 by omega)) (by omega))

end QGCT.Quantum.Promised
