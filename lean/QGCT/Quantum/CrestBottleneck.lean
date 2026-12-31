module

public import QGCT.Quantum.CrestTariff

/-!
# Four producers require an extra payment after a collision
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h q u v : Fin C.size} {p : Wire n C.size} {L : Finset (Fin C.size)}
    {s : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

/-- If every collision sends another payment downstream then the
payments of four sources cannot all be confined to two sites. -/
lemma two_slot (D : Frame C A π) (hf : 4 ≤ F.card)
    (hl : L ⊆ D.live) (he : ∀ g ∈ F, (D.exits g ∩ L).Nonempty)
    (hc : ∀ q ∈ L, 1 < (D.contacts F q).card → ∃ h ∈ L, q < h) :
    3 ≤ L.card := by
  obtain ⟨g,hg⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) hf)
  obtain ⟨u,hu⟩ := he _ hg
  obtain ⟨v,hv,hmax⟩ := exists_max_image L id ⟨u,(mem_inter.mp hu).2⟩
  have h₁ : (D.contacts F v).card ≤ 1 := by
    by_contra! h
    obtain ⟨p,hp,he⟩ := hc _ hv h
    exact he.not_ge (hmax _ hp)
  have h₂ := sum_le_sum (s:=F) fun g hg =>
    show 1 ≤ (D.exits g ∩ L).card from card_pos.mpr (he _ hg)
  rw [sum_const,smul_eq_mul,mul_one,D.incidence _ hl,← add_sum_erase _ _ hv] at h₂
  have h₃ := sum_le_sum (s:=L.erase v) fun p _ => D.contacts_size F p
  rw [sum_const,smul_eq_mul,card_erase_of_mem hv] at h₃
  omega

end QGCT.Quantum.Residual.Frame
