module

public import QGCT.Quantum.RidgeFringe

/-!
# Charging collisions by counting contacts twice
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h q v : Fin C.size} {p : Wire n C.size} {H : Finset (Fin C.size)}
    {L : Finset (Fin C.size)} {s : Fin C.size} {W : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

/-- Every source has a user in L. A two-source collision has one as well.
Charging both incidences gives a two-thirds lower bound without enumerating
the possible collision patterns. -/
theorem occupied (D : Frame C A π) (hl : L ⊆ D.live) (hd : Disjoint F L)
    (he : ∀ g ∈ F, (D.exits g ∩ L).Nonempty)
    (hc : ∀ q ∈ L, 1 < (D.contacts F q).card → (D.exits q ∩ L).Nonempty) :
    2*F.card ≤ 3*L.card := by
  let Q := L.filter fun q => 1 < (D.contacts F q).card
  have h₁ := sum_le_sum (s:=F) fun g hg =>
    show 1 ≤ (D.exits g ∩ L).card from card_pos.mpr (he _ hg)
  rw [sum_const,smul_eq_mul,mul_one,D.incidence _ hl] at h₁
  have h₂ := sum_le_sum (s:=Q) fun q hq =>
    show 1 ≤ (D.exits q ∩ L).card from card_pos.mpr
      (hc _ (mem_filter.mp hq).1 (mem_filter.mp hq).2)
  rw [sum_const,smul_eq_mul,mul_one,D.incidence _ hl] at h₂
  have h₃ := sum_le_sum (s:=L) fun q _ =>
    D.sum_contacts q (hd.mono_right (show Q ⊆ L from filter_subset _ _))
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm L.card] at h₃
  have h₄ : ∀ q ∈ L, (D.contacts F q).card ≤ 1 + if 1 < (D.contacts F q).card then 1 else 0 := by
    intro q _
    have := D.contacts_size F q
    split <;> omega
  have h₅ := sum_le_sum h₄
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_boole] at h₅
  change _ ≤ L.card + Q.card at h₅
  omega

lemma layers_nine (hc : W.card ≤ 9) (he : ∀ g ∈ W, D.exits g ⊆ H ∪ W) :
    D.Layers 9 H W := by
  refine ⟨fun g => (W.filter (· < g)).card,?_⟩
  intro g hg
  have h₁ : W.filter (· < g) ⊂ W :=
    ⟨filter_subset _ _,fun h => (mem_filter.mp (h hg)).2.false⟩
  refine ⟨(card_lt_card h₁).trans_le hc,?_⟩
  intro p hp
  rcases mem_union.mp (he _ hg hp) with h|h
  · exact Or.inl h
  refine Or.inr ⟨h,card_lt_card ⟨?_,?_⟩⟩
  · intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.trans (exit_lt hp)⟩
  intro h
  exact (mem_filter.mp (h (mem_filter.mpr ⟨hg,exit_lt hp⟩))).2.false

end QGCT.Quantum.Residual.Frame
