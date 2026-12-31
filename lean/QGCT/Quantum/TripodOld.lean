module

public import QGCT.Quantum.TripodLift

/-!
# Keeping the original savings when new outputs are discarded

An alias used to recover a first-stage saving is an actual operand, hence cannot refer to a newly discarded gate. The new rules are lifted from positions outside the covered set.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Localize

variable {n s : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g h : Fin C.size} {w : Wire n C.size}
  {H B : Finset (Fin C.size)} {z x : BitString n} {T : Finset (Fin n)}

open scoped Classical

def main (g : Fin s) := addr g 11

lemma main_inj : Function.Injective (main (s:=s)) :=
  fun _ _ e => congrArg Prod.fst (finProdFinEquiv.injective e)

lemma quiet_lift (M : Assignment A) (h : Quiet C B w) :
    Quiet M.circuit (B.image main) (lift w) := by
  intro t ht e
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
  exact h r hr (lift_gate e)

variable (M : Assignment A)
  (hu : ∀ d ∈ B, ∀ h, Feeds C d h → h ∉ covered A)

include hu in
lemma old_rule (t : Fin (C.size*12)) (ht : t ∉ (covered A)ᶜ.image main) :
    ∃ Q ⊆ used A, Q.card ≤ 6 ∧ Rule M.circuit (B.image main) M.z Q t := by
  obtain ⟨⟨g,i⟩,rfl⟩ := finProdFinEquiv.surjective t
  by_cases hi : i = 11
  swap
  · exact ⟨_,M.localPins_sub g,M.localPins_size g,Or.inl
      ⟨M.value M.z (ref g i),fun _ h => M.helper_fixed h i hi⟩⟩
  subst i
  have hg : g ∈ covered A :=
    Classical.byContradiction fun e => ht (mem_image_of_mem main (mem_compl.mpr e))
  cases e : M.pulse M.z g with
  | true =>
    exact ⟨_,M.localPins_sub g,M.localPins_size g,Or.inl ⟨traceAt C M.z (.gate g),
      fun _ h => M.activated_main ((M.pulse_eq h).trans e)⟩⟩
  | false =>
    have he (x : BitString n) : traceAt M.circuit x (.gate (main g)) = traceAt C x (.gate g) :=
      (M.value_lift x (.gate g)).trans (M.inactive_trace e x).1
    rcases mem_union.mp hg with hs|hs
    · obtain ⟨p,hp,hg'⟩ := mem_biUnion.mp hs
      have hd : g ∉ p.dead := fun h => watch_dead hp h ((M.false_iff _).mp (M.pulse_off e).1)
      refine ⟨p.labels,subset_biUnion_of_mem Gain.labels hp,p.label_count.trans (by decide),?_⟩
      rcases M.saved hp (p.saved g hg' hd) with ⟨b,hb⟩|⟨w,hw,hv⟩
      · exact Or.inl ⟨b,fun x h => (he x).trans (hb x h)⟩
      have hq : Quiet C B w := by
        intro d hd h
        subst w
        exact hu d hd _ hw hg
      refine Or.inr ⟨lift w,lift_prior (earlier hw) _,quiet_lift M hq,?_⟩
      intro x h
      exact ((he x).trans (hv x h)).trans
        ((M.value_lift x w).trans ((M.inactive_trace e x).2 w hw)).symm
    obtain ⟨p,hp,b,hb⟩ := mem_locked.mp hs
    obtain ⟨hi,hj⟩ := M.agree p hp
    exact ⟨p.labels,subset_biUnion_of_mem Gain.labels hp,p.label_count.trans (by decide),
      Or.inl ⟨b,fun x h => (he x).trans (hb _ ((h _ (by simp [Gain.labels])).trans hi)
        ((h _ (by simp [Gain.labels])).trans hj))⟩⟩

def Bypass (C : Circuit signature n 1) (B : Finset (Fin C.size)) (z : BitString n)
    (T : Finset (Fin n)) (g : Fin C.size) :=
  (∃ b, ∀ x, Scope.Fixed x z T → traceAt C x (.gate g) = b) ∨
    ∃ w ∈ args C g, Quiet C B w ∧
      ∀ x, Scope.Fixed x z T → traceAt C x (.gate g) = traceAt C x w

lemma new_rule (ha : Pruned A) (hg : g ∉ covered A)
    (h : Bypass C B M.z T g) : Rule M.circuit (B.image main) M.z T (main g) := by
  rcases h with ⟨b,hb⟩|⟨w,hw,hq,hv⟩
  · exact Or.inl ⟨b,fun x hx => (free_value M ha hg x).trans (hb x hx)⟩
  refine Or.inr ⟨lift w,lift_prior (earlier hw) _,quiet_lift M hq,?_⟩
  intro x hx
  refine ((free_value M ha hg x).trans (hv x hx)).trans ?_
  exact ((M.value_lift x w).trans ((M.inactive_trace (unmasked M ha hg) x).2 w hw)).symm

end QGCT.Quantum.Tripod
