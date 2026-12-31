module

public import QGCT.Quantum.CompanionDetach

/-!
# Two slot charges per single reader up to distinct binary parents
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {D : Frame C A (fun _ => True)} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}
variable {J B : Finset (Fin C.size)}

variable {τ r' l' : ℕ}

def side (D : Frame C A (fun _ => True)) (k : ℕ) :=
  D.companions (D.solo k) ∩ D.binary

lemma available_slots (D : Frame C A (fun _ => True)) (B U V : Finset (Fin C.size))
    (hs : U ⊆ V) (h : B ⊆ (V \ U).biUnion D.parents) :
    B.card + 2*U.card ≤ V.card + (V ∩ D.binary).card + (U \ D.binary).card := by
  have hh : B.image (Wire.gate : Fin C.size → Wire n C.size) ⊆
      (V \ U).biUnion (fun g => (D.form g).deps) := by
    refine image_subset_iff.mpr ?_
    intro g hg
    obtain ⟨t,ht,hq⟩ := mem_biUnion.mp (h hg)
    exact mem_biUnion.mpr ⟨t,ht,(mem_filter.mp hq).2⟩
  have he := (card_le_card hh).trans (D.used_slots (V \ U))
  have h₁ : Function.Injective (Wire.gate : Fin C.size → Wire n C.size) :=
    fun _ _ _ => Wire.gate.inj (by assumption)
  rw [card_image_of_injective _ h₁,
    show ((V \ U).filter fun g => g ∈ D.binary) = (V ∩ D.binary) \ (U ∩ D.binary) from
      by ext; simp;tauto] at he
  have h₂ := card_sdiff_add_card_eq_card hs
  have h₃ := card_sdiff_add_card_eq_card
    (show U ∩ D.binary ⊆ V ∩ D.binary from inter_subset_inter hs le_rfl)
  have h₄ := card_sdiff_add_card_inter U D.binary
  omega

namespace Escapes

variable (a : D.Escapes k P X Y τ)
    (hf : D.flexible k P X Y)
    (hw : ∀ i U, D.Box k X Y i U → (k+1)^(τ+1) < U.card)

include a hf hw

theorem reinforced :
    (D.leaving k X Y τ).card + 2*(D.singles k X Y).card ≤
    (D.exterior k X Y τ).card + (D.side k).card +
      (D.heavy k).card + (D.rim k X Y τ).card + 1 := by
  let L := D.leaving k X Y τ
  let V := D.exterior k X Y τ
  let H := V ∩ D.binary
  let N := D.inverters k X Y
  let B := D.sites k X Y
  let E := D.exceptions k X Y τ ∪ D.side k
  let F := L ∪ (H ∪ N)
  have hn : N ⊆ V := sdiff_subset.trans a.sites_out
  have hs : H ∪ N ⊆ V := union_subset inter_subset_left hn
  have hd : Disjoint L (H ∪ N) :=
    disjoint_left.mpr fun _ hl hu => (mem_sdiff.mp (mem_sdiff.mp (hs hu)).1).2 (mem_filter.mp hl).1
  have ht : Disjoint H N :=
    disjoint_left.mpr fun _ he hh => (mem_sdiff.mp hh).2 (mem_inter.mp he).2
  have hc : F.card = L.card+(H.card+N.card) := by
    unfold F
    rw [card_union_of_disjoint hd,card_union_of_disjoint ht]
  have h₁ : F \ E ⊆ (V \ B).biUnion D.parents := by
    intro g hg
    obtain ⟨h,he⟩ := mem_sdiff.mp hg
    obtain ⟨he,hp⟩ := notMem_union.mp he
    have hout : (∃ q ∈ V, q ∈ D.exits g) ∧ (g ∈ D.binary ∨ g ∈ N) := by
      rcases mem_union.mp h with e|e
      · obtain ⟨hd,hu⟩ := mem_filter.mp e
        obtain ⟨i,hi,r,ht⟩ := front hd
        obtain ⟨_,_,hpair⟩ := a.pair hi ht
        exact ⟨hu,Or.inl hpair.binary⟩
      rcases mem_union.mp e with h₁|h₂
      · obtain ⟨hv,hb⟩ := mem_inter.mp h₁
        exact ⟨outer_next hv hb he,Or.inl hb⟩
      have h₃ : g ∉ D.heavy k :=
        fun e => he (mem_insert_of_mem (mem_union_left _ e))
      exact ⟨a.negative_out hw h₂ h₃,Or.inr h₂⟩
    obtain ⟨⟨q,hq,hr⟩,hb⟩ := hout
    refine mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨hq,?_⟩,mem_filter.mpr ⟨mem_univ _,feeds hr⟩⟩
    intro hm
    rcases hb with e|e
    · exact hp (mem_inter.mpr ⟨a.side_mem hm hr,e⟩)
    exact a.no_inverter hf e hm hr
  have h₂ := D.available_slots _ _ _ a.sites_out h₁
  have h₃ : F.card ≤ (F \ E).card + E.card := card_le_card_sdiff_add_card
  have h₄ : E.card ≤ (D.heavy k).card + (D.rim k X Y τ).card + 1 + (D.side k).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _)
  have h₅ := a.sites_count
  change (F \ E).card + 2*(D.sites k X Y).card ≤ V.card + H.card + N.card at h₂
  change L.card + _ ≤ V.card + _ + _ + _ + _
  omega

theorem structural_three (b : D.Dense k P X Y 3) :
    15*(D.selected k X Y).card ≤ 4*D.live.card + 7*(D.singles k X Y).card +
      4*(D.side k).card+6*(D.heavy k).card + 4*(D.rim k X Y τ).card + 4 := by
  have h₁ := a.leaves
  have h₂ := a.reinforced hf hw
  have h₃ := b.chamber_cost (by decide) τ
  have h₄ := a.double_count
  have h₅ : (D.doubles k X Y).card + (D.singles k X Y).card =
      (D.selected k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₆ : (D.exterior k X Y τ).card + (D.chamber k X Y τ).card =
      (D.rest k X Y).card := card_sdiff_add_card_eq_card (D.chamber_sub _ _ _ _)
  have h₇ : (D.trapped k X Y τ).card + (D.leaving k X Y τ).card =
      (D.frontline k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₈ : (D.rest k X Y).card + (D.frontline k X Y).card =
      D.live.card := card_sdiff_add_card_eq_card (D.front_sub _ _ _)
  omega

end Escapes

end Frame
end QGCT.Quantum.Residual
