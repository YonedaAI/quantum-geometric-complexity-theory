module

public import QGCT.Quantum.GroveChart

/-!
# Payments that survive overlaps with other locally fixed gates

Keep every original charged gate and add arbitrary binary gates with
a locally constant operand. Such a gate may already be locally fixed
on other pins. The calculation only requires disjointness from the
original paid gates.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Grove

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Guard
open QGCT.Quantum.Localize QGCT.Quantum.Frontier
open QGCT.Quantum.Tripod (Preset Redundant)

variable {m k t : ℕ} {C : Circuit signature (m*m) 1}
    {A : Finset (Gain C (arcInputs m))} {g h : Fin C.size}
    {T : Finset (Fin (m*m))} {H : Finset (Fin C.size)}
    {M : Assignment A}

open scoped Classical

structure Additions (M : Assignment A) (k : ℕ)
    (T : Finset (Fin (m*m))) (H : Finset (Fin C.size)) : Prop where
  valid : ∀ g ∈ H, OpenGate A g
  pins : ∀ g ∈ H, ∃ Q ⊆ T, Q.card ≤ k ∧ Redundant C M.z Q g

namespace Additions

variable (D : Additions M k T H)

include D

lemma simple (hk : 6 ≤ k) (hg : g ∈ H) :
    Limited k M.circuit M.z (used A ∪ T) (addr g 11) := by
  cases he : M.pulse M.z g with
  | true =>
    refine ⟨_,(M.localPins_sub g).trans subset_union_left,(M.localPins_size g).trans hk,
      Or.inl ⟨traceAt C M.z (.gate g),?_⟩⟩
    exact fun _ h => M.activated_main ((M.pulse_eq h).trans he)
  | false =>
    obtain ⟨Q,hQ,hk,hr⟩ := D.pins _ hg
    refine ⟨Q,hQ.trans subset_union_right,hk,?_⟩
    rcases Tripod.Redundant.bypass (D.valid _ hg).binary hr
        (B:=∅) (by simp) with ⟨b,hb⟩ | ⟨w,hw,_,hv⟩
    · refine Or.inl ⟨b,?_⟩
      intro x h
      exact (M.value_lift x (.gate g)).trans ((M.inactive_trace he x).1.trans (hb x h))
    refine Or.inr ⟨lift w,lift_prior (earlier hw) _,?_⟩
    intro x h
    change M.value x (lift (.gate g)) = M.value x (lift w)
    rw [M.value_lift,M.value_lift,(M.inactive_trace he x).1,
      (M.inactive_trace he x).2 _ hw,hv x h]

theorem budget (a : Pack A) (hk : 6 ≤ k) (o : Fin C.size) (ho : C.outputs 0 = .gate o) :
    ∃ D : Chart M.circuit (arcInputs m), D.Bound k ∧
      D.binary.card+3*(m*(m-1))+A.card+(leftovers A).card+H.card ≤
        C.size+3*D.active.card+3*T.card := by
  let B := (spent A ∪ H)ᶜ.image (fun g => addr g 11)
  have hs (t) (ht : t ∉ B) : Limited k M.circuit M.z (used A ∪ T) t := by
    by_cases hu : t ∈ Assignment.untouched (A:=A)
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp hu
      have he : g ∈ H := Classical.byContradiction fun h =>
        ht (mem_image_of_mem (fun g => addr g 11) (mem_compl.mpr
          (notMem_union.mpr ⟨mem_compl.mp hg,h⟩)))
      exact D.simple hk he
    obtain ⟨Q,hQ,hc,he⟩ := M.all_simple t hu
    exact ⟨Q,hQ.trans subset_union_left,hc.trans hk,he⟩
  have he : M.circuit.outputs 0 = .gate (addr o 11) := by
    change lift (C.outputs 0) = _
    rw [ho];rfl
  obtain ⟨L,hb,ha,hg⟩ := chart hs _ he (arcInputs m)
  refine ⟨L,hb,?_⟩
  let Z := (spent A ∪ H) ∪ leftovers A
  have hs' : L.binary ⊆ Zᶜ.image (fun g => addr g 11) := by
    intro t ht
    obtain ⟨hu,hbin⟩ := hg _ ht
    obtain ⟨g,hmem,rfl⟩ := mem_image.mp hu
    refine mem_image_of_mem _ (mem_compl.mpr (notMem_union.mpr ⟨mem_compl.mp hmem,?_⟩))
    intro hn
    unfold Binary at hbin
    rw [original_op] at hbin
    exact not_lt_of_ge hbin (mem_filter.mp (mem_sdiff.mp hn).1).2
  have hd : Disjoint (spent A) H :=
    disjoint_right.mpr fun g h => (D.valid g h).outside
  have he' : Disjoint (spent A ∪ H) (leftovers A) := by
    refine disjoint_left.mpr ?_
    intro g h hn
    rcases mem_union.mp h with h|h
    · exact (mem_sdiff.mp hn).2 (spent_sub _ h)
    exact not_lt_of_ge (D.valid g h).binary (mem_filter.mp (mem_sdiff.mp hn).1).2
  have hr : L.binary.card ≤ Zᶜ.card := (card_le_card hs').trans card_image_le
  have ht : Z.card = (spent A).card+H.card+(leftovers A).card := by
    rw [card_union_of_disjoint he',card_union_of_disjoint hd]
  have hz := card_add_card_compl Z
  rw [Fintype.card_fin] at hz
  have hv : (arcInputs m).card ≤ (arcInputs m \ (used A ∪ T)).card+(used A ∪ T).card :=
    card_le_card_sdiff_add_card
  rw [card_arcInputs] at hv
  have := card_union_le (used A) T
  have := a.bounds
  rw [ha]
  omega

end Additions

end QGCT.Quantum.Grove
