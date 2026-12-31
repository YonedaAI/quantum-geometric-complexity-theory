module

public import QGCT.Quantum.PairedTransmit

/-!
# Paying a simultaneous batch of ordinary and conditional removals
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Scope
open QGCT.Quantum.Localize QGCT.Quantum.Frontier
open QGCT.Quantum.Tripod (Preset Redundant)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
    {A : Finset (Gain C (arcInputs m))} {g h : Fin C.size} {i j : Fin (m*m)}
    {T S W L : Finset (Fin (m*m))} {H : Finset (Fin C.size)}
    {x y z : BitString (m*m)} {M : Assignment A}

open scoped Classical

open QGCT.Quantum.Promised (Resolved Rich depth)
variable {P : BitString (m*m) → Prop} {Q : Finset (Fin (m*m))}

def pins (A : Finset (Gain C (arcInputs m))) (T : Finset (Fin (m*m))) :=
  (used A ∪ T) ∪ (arcInputs m)ᶜ

lemma from_signal (M : Assignment A) (i : Fin (m*m))
    (hQ : Q ⊆ pins A T) (hq : Q.card ≤ 6)
    (ht : ∀ x, P x → Scope.Fixed x M.z Q → traceAt C x (.gate g) = x i) :
    Resolved M.circuit P M.z (pins A T) (addr g 11) := by
  cases he : M.pulse M.z g with
  | true =>
    refine ⟨_,((M.localPins_sub g).trans subset_union_left).trans subset_union_left,
      M.localPins_size g,Or.inl ⟨traceAt C M.z (.gate g),?_⟩⟩
    exact fun _ _ h => M.activated_main ((M.pulse_eq h).trans he)
  | false =>
    refine ⟨Q,hQ,hq,Or.inr ⟨.input i,Nat.zero_le _,?_⟩⟩
    exact fun x hx h => (M.value_lift x (.gate g)).trans
      ((M.inactive_trace he x).1.trans (ht x hx h))

lemma from_saved (M : Assignment A) (hg : OpenGate A g)
    (hQ : Q ⊆ T) (hq : Q.card ≤ 6) (hr : Redundant C M.z Q g) :
    Resolved M.circuit P M.z (pins A T) (addr g 11) := by
  have h : Grove.Additions M 6 T {g} := by
    constructor
    · simpa using hg
    simpa using (show ∃ Q ⊆ T, Q.card ≤ 6 ∧ Redundant C M.z Q g from ⟨Q,hQ,hq,hr⟩)
  obtain ⟨U,hu,hs,he⟩ := h.simple le_rfl (mem_singleton_self _)
  exact Promised.weaken _ ⟨U,hu.trans subset_union_left,hs,he⟩

theorem collect (h : Pack A) (hk : 0 < k) (hm : 12*depth k+30 ≤ m)
    (hm' : Localize.margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ha : Disjoint (spent A) H) (M : Assignment A)
    (hp : Rich P (depth k))
    (hr : ∀ g ∈ H, Resolved M.circuit P M.z (pins A T) (addr g 11)) :
    3*k*(m*(m-1))+k*(A.card+H.card) ≤
      (k+55512)*C.size+196*(m*(m-1))+3*k*T.card := by
  let B := (spent A ∪ H)ᶜ.image (fun g => addr g 11)
  have hs (t) (ht : t ∉ B) : Resolved M.circuit P M.z (pins A T) t := by
    by_cases hu : t ∈ Assignment.untouched (A:=A)
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp hu
      exact hr g (Classical.byContradiction fun h =>
        ht (mem_image_of_mem (fun g => addr g 11) (mem_compl.mpr
          (notMem_union.mpr ⟨mem_compl.mp hg,h⟩))))
    obtain ⟨Q,hQ,hq,he⟩ := Promised.weaken P (M.all_simple t hu)
    exact ⟨Q,(hQ.trans subset_union_left).trans subset_union_left,hq,he⟩
  have ht := Promised.charge hk hm hm' (M.computes hc) hp hs
  have heq : arcInputs m \ pins A T = arcInputs m \ (used A ∪ T) := by
    ext
    simp [pins]
    tauto
  rw [heq] at ht
  have hb : (B.filter (Binary M.circuit)).card ≤ (spent A ∪ H)ᶜ.card :=
    (card_le_card (filter_subset _ _)).trans card_image_le
  have hz := card_add_card_compl (spent A ∪ H)
  rw [Fintype.card_fin,card_union_of_disjoint ha] at hz
  have hv : (arcInputs m).card ≤ (arcInputs m \ (used A ∪ T)).card+(used A ∪ T).card :=
    card_le_card_sdiff_add_card
  rw [card_arcInputs] at hv
  have hm : 3*(m*(m-1))+A.card+H.card+(spent A ∪ H)ᶜ.card ≤
      C.size+3*(arcInputs m \ (used A ∪ T)).card+3*T.card := by
    have := card_union_le (used A) T
    have := h.bounds
    omega
  have hs' : M.circuit.size = C.size*12 := rfl
  linarith only [ht,hs',Nat.mul_le_mul_left k hb,Nat.mul_le_mul_left k hm]

end QGCT.Quantum.Paired
