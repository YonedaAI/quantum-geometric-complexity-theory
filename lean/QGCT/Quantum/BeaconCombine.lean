module

public import QGCT.Quantum.BeaconPanels

/-!
# Combining local input aliases with all existing gain charges

Local input aliases may use any diagonal flags in addition to the
coordinates already charged to the packing. The common promise can
itself depend on the simultaneous realization of the packing.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Beacon

open QGCT.BooleanSemantics QGCT.Quantum.Scope QGCT.Quantum.Guard

variable {m k : ℕ} {C : Circuit signature (m*m) 1} {P : BitString (m*m) → Prop}
  {z : BitString (m*m)} {T : Finset (Fin (m*m))} {H : Finset (Fin C.size)}

open QGCT.Quantum.Promised
open QGCT.Quantum.Localize QGCT.Quantum.Frontier

variable {A : Finset (Gain C (arcInputs m))} {g : Fin C.size}

def scopeOf (A : Finset (Gain C (arcInputs m))) := used A ∪ (arcInputs m)ᶜ

lemma extend {D : Circuit signature (m*m) 1} {r : Fin D.size}
    (hs : Localize.Simple D z (used A) r) :
    Resolved D P z (scopeOf A) r := by
  obtain ⟨Q,hQ,hc,hv⟩ := weaken P hs
  exact ⟨Q,hQ.trans subset_union_left,hc,hv⟩

lemma transmit (M : Assignment A) (i : Fin (m*m))
    {Q : Finset (Fin (m*m))}
    (hQ : Q ⊆ scopeOf A) (hq : Q.card ≤ 6)
    (ht : ∀ x, P x → Fixed x M.z Q → traceAt C x (.gate g) = x i) :
    Resolved M.circuit P M.z (scopeOf A) (addr g 11) := by
  cases he : M.pulse M.z g with
  | true =>
    refine ⟨_,(M.localPins_sub g).trans subset_union_left,M.localPins_size g,
      Or.inl ⟨traceAt C M.z (.gate g),?_⟩⟩
    exact fun _ _ h => M.activated_main ((M.pulse_eq h).trans he)
  | false =>
    refine ⟨Q,hQ,hq,Or.inr ⟨.input i,Nat.zero_le _,?_⟩⟩
    exact fun x hx h => (M.value_lift x (.gate g)).trans
      ((M.inactive_trace he x).1.trans (ht x hx h))

theorem combine (h : Pack A) (hk : 0 < k) (hm : 12*depth k+30 ≤ m)
    (hm' : Localize.margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (B : Finset (Fin C.size)) (ha : ∀ g ∈ B, Available A g)
    (hp : ∀ M : Assignment A, ∃ P, Rich P (depth k) ∧
      ∀ g ∈ B, ∃ Q ⊆ scopeOf A, Q.card ≤ 6 ∧
        ∃ i, ∀ x, P x → Fixed x M.z Q → traceAt C x (.gate g) = x i) :
    3*k*(m*(m-1))+k*(A.card+(extra A).card+(leftovers A).card+B.card) ≤
      (k+55512)*C.size+196*(m*(m-1)) := by
  classical
  obtain ⟨M⟩ := assignment h ⟨0,Nat.mul_pos (by omega) (by omega)⟩
  obtain ⟨P,hp,hb⟩ := hp M
  let H := (covered A ∪ B)ᶜ.image fun g => addr g 11
  have hs (t) (ht : t ∉ H) : Resolved M.circuit P M.z (scopeOf A) t := by
    by_cases hu : t ∈ Assignment.untouched (A:=A)
    · obtain ⟨g,_,rfl⟩ := mem_image.mp hu
      have hg : g ∈ covered A ∪ B := Classical.byContradiction fun hg =>
        ht (mem_image_of_mem (fun g => addr g 11) (mem_compl.mpr hg))
      rcases mem_union.mp hg with hg | hg
      · exact extend (certified M hg)
      obtain ⟨Q,hQ,hq,i,hi⟩ := hb g hg
      exact transmit M i hQ hq hi
    exact extend (M.all_simple t hu)
  have hc' := charge hk hm hm' (M.computes hc) hp hs
  have heq : arcInputs m \ scopeOf A = arcInputs m \ used A := by
    ext
    simp [scopeOf]
    tauto
  rw [heq] at hc'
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
    obtain ⟨hn,hg'⟩ := ha g hB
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


end QGCT.Quantum.Beacon
