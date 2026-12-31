module

public import QGCT.Quantum.SatWeaveNames

/-!
# Regular projections under binary list encodings
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

open Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM

def Patterned (f : BitString n → List Bool) :=
  ∃ w : Pattern n, ∀ x, fill x w = f x

namespace Patterned

variable {f g : BitString n → List Bool}

lemma constant (l : List Bool) : Patterned (fun _ : BitString n => l) :=
  ⟨plain l,fun _ => fill_plain _ _⟩

lemma append (hf : Patterned f) (hg : Patterned g) :
    Patterned (fun x => f x ++ g x) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨u ++ v,fun x => by rw [fill_append,hu,hv]⟩

lemma framed (hf : Patterned f) : Patterned (fun x => delimit (f x)) := by
  obtain ⟨u,hu⟩ := hf
  exact ⟨frame u,fun x => by rw [fill_frame,hu]⟩

lemma word {e : BitString n → BitString c} (h : Projection e) :
    Patterned (fun x => List.ofFn (e x)) := by
  have he (i : Fin c) : ∃ a : Cell n, ∀ x, read x a = e x i := by
    rcases h i with ⟨z,hz⟩|⟨j,hj⟩
    · exact ⟨.inl z,fun _ => (hz _).symm⟩
    exact ⟨.inr j,fun _ => (hj _).symm⟩
  choose a ha using he
  refine ⟨List.ofFn a,fun x => ?_⟩
  rw [fill,List.map_ofFn,show read x ∘ a = e x by exact funext (fun i => ha i x)]

lemma packed (r : Bool) {e : BitString n → BitString c} (h : Projection e) :
    Patterned (fun x => encNat (Schema.dynamic r (e x))) := by
  simp only [Encoding.encNat_apply,Schema.dynamic_bits]
  exact (constant [r]).append ((word h).append (constant (8:ℕ).bits))

lemma signed {e : BitString n → ℕ} (h : Patterned (fun x => encNat (e x))) (s : Bool) :
    Patterned (fun x => encProd encNat encBool (e x,s)) :=
  h.framed.append (constant [s])

lemma cons {V : Type} {enc : V ↪ List Bool} {a : BitString n → V}
    {l : BitString n → List V} (h : Patterned (fun x => enc (a x)))
    (ht : Patterned (fun x => encList enc (l x))) :
    Patterned (fun x => encList enc (a x :: l x)) := by
  simp only [encList_cons]
  exact h.framed.append ht

lemma mapped {U V : Type} {enc : V ↪ List Bool} (l : List U) (f : BitString n → U → V)
    (h : ∀ i, Patterned (fun x => enc (f x i))) :
    Patterned (fun x => encList enc (l.map (f x))) := by
  induction l with
  | nil => exact constant _
  | cons i l ih =>
    simp only [List.map_cons]
    exact cons (h i) ih

end Patterned

end QGCT.Quantum.SatWeave
