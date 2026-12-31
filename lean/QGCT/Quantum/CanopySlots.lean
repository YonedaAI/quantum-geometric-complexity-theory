module

public import QGCT.Quantum.CanopyWeights

/-!
# Counting the external users of small homogeneous trees in a region
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}
variable {J B : Finset (Fin C.size)}

variable {ρ : ℕ} {W : Finset (Fin C.size)}

namespace Zone

variable (a : D.Zone k P X Y ρ W)

include a

lemma lower : 2*(W ∩ D.frontline k X Y).card ≤
    (D.canopy k P X Y ρ W).card+(D.tips k P X Y ρ W).card := by
  let N := D.canopy k P X Y ρ W
  let E := D.tips k P X Y ρ W
  let M := N \ (W ∩ D.frontline k X Y)
  have hs : N \ E ⊆ M.biUnion (D.contacts N) := by
    intro g hg
    obtain ⟨hn,he⟩ := mem_sdiff.mp hg
    have hg' : D.only g ∈ N := by
      by_contra hu
      exact he (mem_filter.mpr ⟨hn,hu⟩)
    exact mem_biUnion.mpr ⟨D.only g,mem_sdiff.mpr ⟨hg',fun h => (mem_sdiff.mp (a.step_rest hn)).2 (mem_inter.mp h).2⟩,
      mem_filter.mpr ⟨hn,feeds (a.node_step hn)⟩⟩
  have h₁ : (N \ E).card ≤ 2*M.card := by
    refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
    simpa [mul_comm] using sum_le_sum (s:=M) fun g _ => D.contacts_size N g
  have h₂ : E ⊆ N := filter_subset _ _
  have h₃ := card_sdiff_add_card_eq_card h₂
  have h₄ : M.card+(W ∩ D.frontline k X Y).card = N.card :=
    card_sdiff_add_card_eq_card a.included
  change 2*(W ∩ D.frontline k X Y).card ≤ N.card+E.card
  omega

lemma upper : ρ*(D.tips k P X Y ρ W).card ≤
    (ρ-1)*(D.outsideTrees k P X Y ρ W).card+(W ∩ D.frontline k X Y).card := by
  let E := D.tips k P X Y ρ W
  let V := D.outsideTrees k P X Y ρ W
  have h₁ {g r} (hr : r ∈ V) (hg : g ∈ D.contacts E r) : D.only g = r := by
    obtain ⟨he,he'⟩ := mem_filter.mp hg
    have hp : r ∈ D.exits g := mem_filter.mpr ⟨a.live (mem_sdiff.mp hr).1,he'⟩
    rw [a.single_step (mem_filter.mp he).1] at hp
    exact (mem_singleton.mp hp).symm
  have hd : Set.PairwiseDisjoint ↑V (D.contacts E) := by
    intro r hr t ht hn
    exact disjoint_left.mpr fun _ h h' => hn ((h₁ hr h).symm.trans (h₁ ht h'))
  have eq : E = V.biUnion (D.contacts E) := by
    refine Subset.antisymm ?_ (biUnion_subset.mpr fun _ _ => filter_subset _ _)
    exact fun _ hg => mem_biUnion.mpr ⟨_,a.tip_step hg,mem_filter.mpr
      ⟨hg,feeds (a.node_step (mem_filter.mp hg).1)⟩⟩
  obtain ⟨w,hw,hp,hl⟩ := a.weights
  have hc (r) (hr : r ∈ V) :
      ρ*(D.contacts E r).card ≤ (ρ-1)+∑ g ∈ D.contacts E r, w g :=
    pair_cost a.positive _ _ (D.contacts_size _ _) (fun _ h => hp _ (mem_filter.mp h).1)
      (fun _ hg _ hh hn => hl _ (mem_filter.mp hg).1 _ (mem_filter.mp hh).1 hn
        ((h₁ hr hg).trans (h₁ hr hh).symm))
  calc
    ρ*E.card = ∑ r ∈ V, ρ*(D.contacts E r).card :=
      congrArg (ρ*·) ((congrArg Finset.card eq).trans (card_biUnion hd)) |>.trans
        (mul_sum _ _ _)
    _ ≤ ∑ r ∈ V, ((ρ-1)+∑ g ∈ D.contacts E r, w g) := sum_le_sum hc
    _ = (ρ-1)*V.card + ∑ g ∈ E, w g := by
      rw [sum_add_distrib,← sum_biUnion hd,← eq]
      simp [mul_comm]
    _ ≤ _ := Nat.add_le_add_left hw _

lemma outside_slots (hs : ∀ i ∈ S,
    ∃ q ∈ W, q ∈ D.rest k X Y ∧ Wire.input i ∈ (D.form q).deps) : (D.tips k P X Y ρ W).card+S.card ≤
    2*(D.outsideTrees k P X Y ρ W).card := by
  let E := D.tips k P X Y ρ W
  let V := D.outsideTrees k P X Y ρ W
  have h₂ : Disjoint (E.image (Wire.gate : Fin C.size → Wire n C.size))
      (S.image Wire.input) := by
    apply disjoint_left.mpr
    intro w hw hu
    obtain ⟨_,_,rfl⟩ := mem_image.mp hw
    obtain ⟨_,_,e⟩ := mem_image.mp hu
    cases e
  have h₃ : E.image Wire.gate ∪ S.image Wire.input ⊆
      V.biUnion (fun g => (D.form g).deps) := by
    apply union_subset
    · exact image_subset_iff.mpr fun _ hg => mem_biUnion.mpr
        ⟨_,a.tip_step hg,feeds (a.node_step (mem_filter.mp hg).1)⟩
    apply image_subset_iff.mpr
    intro i hi
    obtain ⟨q,hq,hr,he⟩ := hs i hi
    exact mem_biUnion.mpr ⟨_,singleton_out hq hr he,he⟩
  have h := card_le_card h₃
  have h₄ : Function.Injective (Wire.gate : Fin C.size → Wire n C.size) :=
    fun _ _ e => Wire.gate.inj e
  have h₅ : Function.Injective (Wire.input : Fin n → Wire n C.size) :=
    fun _ _ e => Wire.input.inj e
  rw [card_union_of_disjoint h₂,card_image_of_injective _ h₄,
    card_image_of_injective _ h₅] at h
  rw [mul_comm]
  exact h.trans (Scope.Masking.Anchors.union_cost fun g _ => (D.form g).card_deps)

theorem estimate (hs : ∀ i ∈ S,
    ∃ q ∈ W, q ∈ D.rest k X Y ∧ Wire.input i ∈ (D.form q).deps) :
    (2*ρ+1)*(W ∩ D.frontline k X Y).card + S.card ≤ (ρ+1)*W.card := by
  have h₁ := a.lower
  have h₂ := a.upper
  have h₃ := a.outside_slots hs
  have h₄ : (D.outsideTrees k P X Y ρ W).card + (D.canopy k P X Y ρ W).card = W.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₅ := Nat.sub_add_cancel a.positive
  linarith only [Nat.mul_le_mul_left (ρ+1) h₁,h₂,h₃,congrArg ((ρ+1)*·) h₄,
    congrArg (· * (D.outsideTrees k P X Y ρ W).card) h₅]

end Zone

theorem Dense.structural (a : D.Dense k P X Y 6) :
    26*(D.selected k X Y).card ≤ 7*D.live.card + 25*(D.singles k X Y).card := by
  have hz : D.Zone k P X Y 6 D.live :=
    ⟨a,le_rfl,by decide,fun _ _ h _ => (mem_sdiff.mp h).1⟩
  have h := hz.estimate (S:=D.singles k X Y) (by
    intro i hi
    obtain ⟨q,hq,he⟩ := a.enters hi
    exact ⟨q,(mem_sdiff.mp hq).1,hq,he⟩)
  rw [inter_eq_right.mpr (D.front_sub k X Y)] at h
  have h₄ := a.double_count
  have h₅ : (D.doubles k X Y).card + (D.singles k X Y).card = (D.selected k X Y).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

end Frame
end QGCT.Quantum.Residual
