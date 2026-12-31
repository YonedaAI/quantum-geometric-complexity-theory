module

public import QGCT.Quantum.LocalizeHelpers

/-!
# Local simplifications survive the circuit expansion
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Localize

variable {n s : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g : Fin C.size} {w : Wire n C.size}
  {x : BitString n}

open QGCT.BooleanSemantics QGCT.Quantum.Elimination

def Simple (C : Circuit signature n 1) (z : BitString n) (T : Finset (Fin n))
    (g : Fin C.size) : Prop :=
  ∃ P ⊆ T, P.card ≤ 6 ∧
    ((∃ b, ∀ x, Scope.Fixed x z P → traceAt C x (.gate g) = b) ∨
      ∃ w : Wire n C.size, w.rank ≤ g.val ∧
        ∀ x, Scope.Fixed x z P → traceAt C x (.gate g) = traceAt C x w)

private lemma restrict_eq {z : BitString n} {S : Finset (Fin n)} (h : Scope.Fixed x z S) :
    mix S z x = x := by
  funext t
  by_cases ht : t ∈ S
  · exact (ite_eq_left ht).trans (h _ ht).symm
  exact ite_eq_right ht

namespace Assignment

variable (M : Assignment A)

lemma saved {p : Gain C E} (hp : p ∈ A) (hs : Saved C p.i p.j p.b g) :
    (∃ b, ∀ x, Scope.Fixed x M.z p.labels → traceAt C x (.gate g) = b) ∨
      ∃ w ∈ args C g, ∀ x, Scope.Fixed x M.z p.labels →
        traceAt C x (.gate g) = traceAt C x w := by
  let R := mix p.labels M.z
  have he {x} (h : Scope.Fixed x M.z p.labels) (w : Wire n C.size) :
      valueOn C R w x = traceAt C x w := by unfold valueOn R;rw [restrict_eq h]
  by_cases hc : Constant (valueOn C R (.gate g))
  · obtain ⟨b,hb⟩ := hc
    exact Or.inl ⟨b,fun _ h => (he h _).symm.trans (hb _)⟩
  obtain ⟨w,hw,b,hb⟩ := hs
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
  have ha' : Constant (valueOn C R ((C.program.lines g).wires a)) := by
    obtain ⟨hi,hj⟩ := M.agree p hp
    exact ⟨b,fun x => hb _ ((ite_eq_left (show p.i ∈ p.labels by simp [Gain.labels])).trans hi)
      ((ite_eq_left (show p.j ∈ p.labels by simp [Gain.labels])).trans hj)⟩
  rw [valueOn_gate] at hc
  obtain ⟨j,hj⟩ := bypass _ a (fun t => valueOn C R ((C.program.lines g).wires t)) ha' hc
  refine Or.inr ⟨_,mem_image_of_mem _ (mem_univ j),?_⟩
  intro x h
  rw [← he h,← he h ((C.program.lines g).wires j),valueOn_gate,hj]

lemma main_simple (hg : g ∈ spent A) : Simple M.circuit M.z (used A) (addr g 11) := by
  cases ht : M.pulse M.z g with
  | true =>
    refine ⟨_,M.localPins_sub g,M.localPins_size g,Or.inl ⟨traceAt C M.z (.gate g),?_⟩⟩
    intro x h
    exact M.activated_main ((M.pulse_eq h).trans ht)
  | false =>
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp hg
    have hd : g ∉ p.dead := fun h => watch_dead hp h ((M.false_iff _).mp (M.pulse_off ht).1)
    refine ⟨p.labels,subset_biUnion_of_mem Gain.labels hp,p.label_count.trans (by decide),?_⟩
    rcases M.saved hp (p.saved g he hd) with ⟨b,hb⟩ | ⟨w,hw,hv⟩
    · refine Or.inl ⟨b,?_⟩
      intro x h
      exact (M.value_lift x (.gate g)).trans ((M.inactive_trace ht x).1.trans (hb x h))
    refine Or.inr ⟨lift w,lift_prior (earlier hw) _,?_⟩
    intro x h
    change M.value x (lift (.gate g)) = M.value x (lift w)
    rw [value_lift,value_lift,(M.inactive_trace ht x).1,(M.inactive_trace ht x).2 _ hw,hv x h]

def untouched := (spent A)ᶜ.image (fun g => addr g 11)

lemma all_simple (t : Fin (C.size*12)) (ht : t ∉ untouched (A:=A)) :
    Simple M.circuit M.z (used A) t := by
  obtain ⟨⟨g,i⟩,rfl⟩ := finProdFinEquiv.surjective t
  by_cases hi : i = 11
  · subst i
    apply M.main_simple
    exact Classical.byContradiction fun hg =>
      ht (mem_image_of_mem (fun g => addr g 11) (mem_compl.mpr hg))
  refine ⟨_,M.localPins_sub g,M.localPins_size g,Or.inl ⟨M.value M.z (ref g i),?_⟩⟩
  exact fun _ h => M.helper_fixed h i hi

end Assignment

end QGCT.Quantum.Localize
