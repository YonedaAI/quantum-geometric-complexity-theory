module

public import QGCT.Quantum.PromisedCharge

/-!
# Simultaneous charging of gains and promised transmissions

The gain compiler keeps the exact answer everywhere. A second
compiler keeps the answer on the rich promise. An already guarded
transmission is either locally constant or passes its raw input.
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

lemma of_transmission (M : Assignment A) (i : Fin (m*m))
    (ht : ∀ x, P x → traceAt C x (.gate g) = x i) :
    Resolved M.circuit P M.z (used A) (addr g 11) := by
  cases he : M.pulse M.z g with
  | true =>
    refine ⟨_,M.localPins_sub g,M.localPins_size g,
      Or.inl ⟨traceAt C M.z (.gate g),?_⟩⟩
    exact fun _ _ h => M.activated_main ((M.pulse_eq h).trans he)
  | false =>
    refine ⟨∅,empty_subset _,Nat.zero_le _,Or.inr ⟨.input i,Nat.zero_le _,?_⟩⟩
    exact fun x hx _ => (M.value_lift x (.gate g)).trans
      ((M.inactive_trace he x).1.trans (ht x hx))

def Available (A : Finset (Gain C (arcInputs m))) (g : Fin C.size) :=
  g ∉ covered A ∧ Binary C g

theorem combine (h : Pack A) (hk : 0 < k) (hm : 12*depth k+30 ≤ m)
    (hm' : Localize.margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hp : Rich P (depth k)) (B : Finset (Fin C.size))
    (hb : ∀ g ∈ B, Available A g ∧ ∃ i, ∀ x, P x → traceAt C x (.gate g) = x i) :
    3*k*(m*(m-1))+k*(A.card+(extra A).card+(leftovers A).card+B.card) ≤
      (k+55512)*C.size+196*(m*(m-1)) := by
  classical
  obtain ⟨M⟩ := assignment h ⟨0,Nat.mul_pos (by omega) (by omega)⟩
  let H := (covered A ∪ B)ᶜ.image fun g => addr g 11
  have hs (t) (ht : t ∉ H) : Resolved M.circuit P M.z (used A) t := by
    by_cases hu : t ∈ Assignment.untouched (A:=A)
    · obtain ⟨g,_,rfl⟩ := mem_image.mp hu
      have hg : g ∈ covered A ∪ B := Classical.byContradiction fun hg =>
        ht (mem_image_of_mem (fun g => addr g 11) (mem_compl.mpr hg))
      rcases mem_union.mp hg with hg | hg
      · exact weaken _ (certified M hg)
      obtain ⟨i,hi⟩ := (hb g hg).2
      exact of_transmission M i hi
    exact weaken _ (M.all_simple t hu)
  have hc' := charge hk hm hm' (M.computes hc) hp hs
  let Z := (covered A ∪ leftovers A) ∪ B
  have hsub : H.filter (Binary M.circuit) ⊆ Zᶜ.image (fun g => addr g 11) := by
    intro t ht
    obtain ⟨hg,hbin⟩ := mem_filter.mp ht
    obtain ⟨g,hmem,rfl⟩ := mem_image.mp hg
    obtain ⟨h₁,h₂⟩ := notMem_union.mp (mem_compl.mp hmem)
    refine mem_image_of_mem _ (mem_compl.mpr (notMem_union.mpr ⟨notMem_union.mpr ⟨h₁,?_⟩,h₂⟩))
    intro hn
    unfold Binary at hbin
    rw [original_op] at hbin
    exact not_lt_of_ge hbin (mem_filter.mp (mem_sdiff.mp hn).1).2
  have hd : Disjoint (covered A ∪ leftovers A) B := by
    refine disjoint_left.mpr ?_
    intro g hg hB
    obtain ⟨hn,hg'⟩ := (hb g hB).1
    rcases mem_union.mp hg with hg | hg
    · exact hn hg
    exact not_lt_of_ge hg' (mem_filter.mp (mem_sdiff.mp hg).1).2
  have hr : (H.filter (Binary M.circuit)).card ≤ Zᶜ.card :=
    (card_le_card hsub).trans card_image_le
  have ht : Z.card = (covered A).card+(leftovers A).card+B.card := by
    rw [card_union_of_disjoint hd,card_union_of_disjoint
      (show Disjoint (covered A) (leftovers A) from sdiff_disjoint.symm)]
  have hz := card_add_card_compl Z
  rw [Fintype.card_fin] at hz
  have hu : used A ⊆ arcInputs m := biUnion_subset.mpr fun p _ => p.label_sub
  have hg := card_sdiff_add_card_eq_card hu
  rw [card_arcInputs] at hg
  have he := h.bounds
  have hf := covered_count A
  have hs' : M.circuit.size = C.size*12 := rfl
  linarith only [hc',hs',Nat.mul_le_mul_left k hr,congrArg (k*·) ht,
    congrArg (k*·) hz,congrArg (k*·) hg,congrArg (k*·) he.1,congrArg (k*·) hf]

end QGCT.Quantum.Promised
