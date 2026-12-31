module

public import QGCT.Cycles.SignedBinomial

/-!
# Exact row threshold when all but one mark must be visible

A restriction to d+1 labels transfers the lower bound to every
nontrivial d-of-m test with d<m.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Signed

open Profiles

variable {I : Type*} [Fintype α] [DecidableEq α]

variable {n d : ℕ}

def threshold (α : Type*) (d : ℕ) (S : Set α) := d≤S.ncard

omit [Fintype α] [DecidableEq α] in
theorem Presents.restrict {β : Type*} {M : Set α → Prop} (h : Presents M n)
    (e : β → α) : Presents (fun S => M (e '' S)) n := by
  obtain ⟨f,g,rfl⟩ := h
  refine ⟨fun i j => f i (e j),fun i j => g i (e j),?_⟩
  funext S
  apply propext
  simp only [differs,Profiles.Balanced,tables,Set.forall_mem_image]

omit [Fintype α] [DecidableEq α] in
theorem threshold_restrict {β : Type*} (e : β ↪ α)
    (h : Presents (threshold α d) n) : Presents (threshold β d) n := by
  change Presents (fun S : Set β => d≤S.ncard) n
  simpa only [threshold,Set.ncard_image_of_injective _ e.injective] using h.restrict e

theorem threshold_faces (hm : 2≤Fintype.card α) :
    threshold α (Fintype.card α-1)=Codim.covers univ := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  funext S
  apply propext
  have he : S.ncard=S.toFinset.card := by
    have h := Set.ncard_coe_finset S.toFinset
    rwa [Set.coe_toFinset] at h
  unfold threshold Codim.covers
  rw [he]
  have hh : Fintype.card α-1≤S.toFinset.card ↔ S.toFinsetᶜ.card≤1 := by
    rw [card_compl]
    omega
  rw [hh,card_le_one_iff_subset_singleton]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,mem_univ _,fun j hj => ?_⟩
    by_contra hn
    have ht : j∈S.toFinsetᶜ := by simp [hn]
    exact (mem_erase.mp hj).1 (mem_singleton.mp (hi ht))
  rintro ⟨i,_,hi⟩
  refine ⟨i,fun j hj => mem_singleton.mpr ?_⟩
  by_contra hne
  have ht := hi (show j ∈ Codim.face i from mem_erase.mpr ⟨hne,mem_univ _⟩)
  exact mem_compl.mp hj (by simp [ht])

theorem threshold_exact (hm : 2≤Fintype.card α) :
    Presents (threshold α (Fintype.card α-1)) n ↔
      Fintype.card α * (Fintype.card α-1).choose (Fintype.card α/2) ≤ 2*n := by
  have hr : (univ : Finset α).Nonempty := card_pos.mp (by rw [card_univ];omega)
  rw [threshold_faces hm,Codim.exact_iff hm hr,Codim.volume,card_univ,Nat.sub_self,pow_zero,one_mul]

omit [DecidableEq α] in
theorem threshold_lower (hd : 0<d) (hm : d<Fintype.card α)
    (h : Presents (threshold α d) n) :
    (d+1)*d.choose ((d+1)/2) ≤ 2*n := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (d+1)) ≤ Fintype.card α from by rw [Fintype.card_fin];omega)
  have ht := threshold_exact (α:=Fin (d+1)) (n:=n) (by rw [Fintype.card_fin];omega)
  rw [Fintype.card_fin,Nat.add_sub_cancel] at ht
  exact ht.mp (threshold_restrict e h)

end Signed

end Switching

end QGCT.Cycles
