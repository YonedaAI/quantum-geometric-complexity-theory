module

public import QGCT.Quantum.SpireMaximal

/-!
# A weighted slot inequality for three trapped readers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h q : Fin C.size} {e : ℕ} {U V M : Finset (Fin C.size)}
    {s : Fin C.size}

open scoped Classical

lemma incidence (D : Frame C A π) (U : Finset (Fin C.size)) (hV : V ⊆ D.live) :
    ∑ q ∈ U, (D.exits q ∩ V).card = ∑ g ∈ V, (D.contacts U g).card := by
  have he (q) : D.exits q ∩ V = V.filter fun g => Wire.gate q ∈ (D.form g).deps := by
    ext g
    simp only [exits,readers,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hV h.1,h.2⟩,h.1⟩⟩
  simp only [he,contacts,card_filter]
  exact sum_comm

def pinch (D : Frame C A π) (U V : Finset (Fin C.size)) :=
  V.filter fun q => 1 < (D.contacts U q).card

def shell (D : Frame C A π) (U V : Finset (Fin C.size)) :=
  V.filter fun q => (D.contacts U q).card = 0 ∨ (D.exits q ∩ V).Nonempty

lemma sum_contacts (D : Frame C A π) (g : Fin C.size) (h : Disjoint U V) :
    (D.contacts U g).card + (D.contacts V g).card ≤ 2 := by
  have hd : Disjoint (D.contacts U g) (D.contacts V g) :=
    h.mono (filter_subset _ _) (filter_subset _ _)
  rw [← card_union_of_disjoint hd]
  have he : D.contacts U g ∪ D.contacts V g = D.contacts (U ∪ V) g := by
    unfold contacts
    rw [filter_union]
  rw [he]
  exact D.contacts_size _ _

lemma local_charge (D : Frame C A π) (h : Disjoint U V) (hg : g ∈ V) :
    3*(D.contacts U g).card + (D.contacts V g).card +
      (if g ∈ D.shell U V then (D.contacts (D.pinch U V) g).card else 0) +
      (if g ∈ D.pinch U V then (D.exits g ∩ V).card else 0) ≤
    4 + 2*(if g ∈ D.pinch U V then 1 else 0) + (D.exits g ∩ V).card := by
  have h₁ := D.sum_contacts g h
  have h₂ : (D.contacts (D.pinch U V) g).card ≤ (D.contacts V g).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  by_cases he : g ∈ D.pinch U V
  · rw [ite_eq_left he,ite_eq_left he]
    have := (mem_filter.mp he).2
    split <;> omega
  rw [ite_eq_right he,ite_eq_right he]
  have h₃ : (D.contacts U g).card ≤ 1 := le_of_not_gt fun h => he (mem_filter.mpr ⟨hg,h⟩)
  split
  · rename_i hs
    rcases (mem_filter.mp hs).2 with e|e
    · omega
    have := card_pos.mpr e
    omega
  omega

theorem weighted (D : Frame C A π) (h : Disjoint U V) (hv : V ⊆ D.live)
    (hu : ∀ g ∈ U, (D.exits g ∩ V).Nonempty)
    (hp : ∀ q ∈ D.pinch U V, 2 ≤ (D.exits q ∩ V).card +
      (D.exits q ∩ D.shell U V).card) :
    3*U.card ≤ 4*V.card := by
  let M := D.pinch U V
  let F := D.shell U V
  have hF : F ⊆ V := filter_subset _ _
  have hM : M ⊆ V := filter_subset _ _
  have h₁ := sum_le_sum (s:=V) (fun g h => D.local_charge (g:=g) (U:=U) (V:=V) ‹Disjoint U V› h)
  have h₂ := sum_le_sum (s:=M) hp
  have h₃ := sum_le_sum (s:=U) (fun g h => show 1 ≤ (D.exits g ∩ V).card from card_pos.mpr (hu _ h))
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm M.card,incidence _ _ (hF.trans hv)] at h₂
  rw [sum_const,smul_eq_mul,mul_one,incidence _ _ hv] at h₃
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at h₁
  rw [← D.incidence V hv] at h₁
  have he : V.filter (· ∈ D.shell U V) = F := filter_mem_eq_inter.trans
    (inter_eq_right.mpr hF)
  have hm : V.filter (· ∈ D.pinch U V) = M := filter_mem_eq_inter.trans
    (inter_eq_right.mpr hM)
  rw [he,hm] at h₁
  linarith only [h₁,h₂,h₃]

end QGCT.Quantum.Residual.Frame
