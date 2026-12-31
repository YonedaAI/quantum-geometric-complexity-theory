module

public import QGCT.Quantum.AssignedGuests
public import QGCT.Quantum.ArcOrders

/-!
# Selecting compatible triples inside a forward triangle

Average the three-color selections over vertex orders. Each arc
contributes twice with probability at least one half, and earns
a further contribution with probability at least one sixth.
Discard arcs in the low reserve only after averaging.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.ArcOrders QGCT.Quantum.Backbone

namespace QGCT.Quantum.Triples.Layout

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
    {D : Finset (Fin (m*m))} {A : Layout C D}

def risingSet (D : Finset (Fin (m*m))) (ρ : Orders m) : Finset ↥D := by
  classical
  exact univ.filter fun i => rising ρ i.val

@[simp] lemma mem_risingSet (ρ : Orders m) (i : ↥D) :
    i ∈ risingSet D ρ ↔ rising ρ i.val := by classical simp [risingSet]

lemma guest_frequency (B : A.Palette) (hd : D ⊆ arcInputs m) (i : ↥D) :
    Fintype.card (Orders m) ≤ 6 * frequency (fun ρ => i ∈ B.guests (risingSet D ρ)) := by
  let N := (A.neighbors i).filter fun j => B.color j = B.other i
  by_cases h : N.Nonempty
  · obtain ⟨j,hj⟩ := h
    have hne : i.val ≠ j.val :=
      fun he => (A.mem_neighbors.mp (mem_filter.mp hj).1).1 (Subtype.ext he.symm)
    apply (rising_separate (hd i.property) (hd j.property) hne).trans
    apply Nat.mul_le_mul_left _ (ArcOrders.monotone ?_)
    intro ρ hρ
    refine (B.mem_guests _ _).mpr ⟨(mem_risingSet _ _).mpr hρ.1,fun x hx he => ?_⟩
    have hxe : x = j := card_le_one.mp (B.sparse i) _ (mem_filter.mpr ⟨hx,he⟩) _ hj
    subst x
    exact fun hh => hρ.2 ((mem_risingSet _ _).mp hh)
  have hle := (rising_half (hd i.property)).trans (Nat.mul_le_mul_left 2
    (ArcOrders.monotone (G := fun ρ => i ∈ B.guests (risingSet D ρ)) fun ρ hρ =>
      (B.mem_guests _ _).mpr ⟨(mem_risingSet _ _).mpr hρ,
        fun x hx he _ => h ⟨x,mem_filter.mpr ⟨hx,he⟩⟩⟩))
  omega

lemma frequency_sum (S : Orders m → Finset ↥D) :
    (∑ i : ↥D, frequency fun ρ => i ∈ S ρ) = ∑ ρ, (S ρ).card := by
  classical
  simp only [frequency,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro ρ _
  calc
    _ = ∑ x : ↥D, if x ∈ S ρ then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ S ρ <;> simp [hi]
    _ = _ := by rw [← card_filter]; exact congrArg Finset.card (by ext; simp)

theorem colored_selection (B : A.Palette) (hd : D ⊆ arcInputs m) :
    ∃ ρ, ∃ T ⊆ risingSet D ρ, 7*D.card ≤ 36*T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (A.pick i).set (A.pick j).set := by
  let S := risingSet D
  let H := fun ρ => B.guests (S ρ)
  have h (i : ↥D) (_ : i ∈ (univ : Finset ↥D)) :
      7*Fintype.card (Orders m) ≤ 6*(2*frequency (fun ρ => i ∈ S ρ) +
        frequency (fun ρ => i ∈ H ρ)) := by
    have hs := (rising_half (hd i.property)).trans (Nat.mul_le_mul_left 2
      (ArcOrders.monotone (G := fun ρ => i ∈ S ρ) fun _ hρ => (mem_risingSet _ _).mpr hρ))
    have hg := guest_frequency B hd i
    unfold H S
    unfold S at hs
    omega
  let w := fun ρ => 2*(S ρ).card + (H ρ).card
  obtain ⟨ρ,_,hρ⟩ := exists_max_image univ w univ_nonempty
  have ht := sum_le_sum h
  rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul,← mul_sum,sum_add_distrib,← mul_sum,
    frequency_sum,frequency_sum,mul_sum,← sum_add_distrib] at ht
  have hmax := sum_le_sum hρ
  rw [sum_const,card_univ,smul_eq_mul] at hmax
  have hw : 7*D.card ≤ 6*w ρ := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Orders m))
    linarith only [ht.trans (Nat.mul_le_mul_left 6 hmax)]
  obtain ⟨T,hT,hsize,hdis⟩ := B.independent (S ρ)
  unfold w H at hw
  exact ⟨ρ,T,hT,by omega,hdis⟩


private lemma forward_of_rising (ρ : Orders m) (i : Fin (m*m))
    (h : rising ρ i) (hh : (finProdFinEquiv.symm (relabel ρ i)).1 ∈ high m k) :
    relabel ρ i ∈ forward m k := by
  obtain ⟨⟨p,q⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp only [rising,Equiv.symm_apply_apply,relabel_edge,mem_forward] at *
  exact ⟨hh,h⟩

lemma reserve_loss (hm : 3*k+4 < m) (ρ : Orders m)
    {T : Finset ↥D} (hT : T ⊆ risingSet D ρ) :
    T.card ≤ (T.filter fun i => relabel ρ i.val ∈ forward m k).card + (3*k+4)*m := by
  let U := T.filter fun i => relabel ρ i.val ∈ forward m k
  have h : (T \ U).card ≤ ((high m k)ᶜ ×ˢ (univ : Finset (Fin m))).card := by
    apply card_le_card_of_injOn (fun i : ↥D => finProdFinEquiv.symm (relabel ρ i.val)) _
      (finProdFinEquiv.symm.injective.comp ((relabel ρ).injective.comp Subtype.val_injective)).injOn
    intro i hi
    obtain ⟨ht,hu⟩ := mem_sdiff.mp hi
    exact mem_product.mpr ⟨mem_compl.mpr fun hh => hu (mem_filter.mpr ⟨ht,
      forward_of_rising ρ _ ((mem_risingSet _ _).mp (hT ht)) hh⟩),mem_univ _⟩
  rw [card_product,card_compl,card_univ,Fintype.card_fin,high_card hm,
    Nat.sub_sub_self hm.le] at h
  have := card_sdiff_add_card_eq_card (show U ⊆ T from filter_subset _ _)
  change T.card ≤ U.card + _
  omega

theorem colored_pack (hm : 3*k+4 < m) (hd : D ⊆ arcInputs m)
    (hr : ∀ i ∈ D, Assignable C i) :
    ∃ (ρ : Orders m) (S : Finset (Fin (m*m))) (G : Finset (Fin C.size)) (z : BitString (m*m)),
      S.image (relabel ρ) ⊆ forward m k ∧
      7*D.card ≤ 36*S.card + 36*((3*k+4)*m) ∧ G.card = 3*S.card ∧
      ∀ g ∈ G, ∃ i ∈ S, Removable C i (z i) g := by
  classical
  let A : Layout C D := ⟨fun i => Classical.choice (hr _ i.property)⟩
  obtain ⟨B⟩ := A.palette
  obtain ⟨ρ,T,hT,hsize,hdis⟩ := colored_selection B hd
  let U := T.filter fun i => relabel ρ i.val ∈ forward m k
  let z := fun i => if hi : i ∈ D then (A.pick ⟨i,hi⟩).bit else false
  have hd' : Set.PairwiseDisjoint (↑U) (fun i => (A.pick i).set) :=
    fun i hi j hj hne => hdis _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 hne
  refine ⟨ρ,U.image Subtype.val,U.biUnion (fun i => (A.pick i).set),z,?_,?_,?_,?_⟩
  · apply image_subset_iff.mpr
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  · rw [card_image_of_injective _ Subtype.val_injective]
    have hx : T.card ≤ U.card + (3*k+4)*m := reserve_loss hm ρ hT
    omega
  · have he (i : ↥D) : (A.pick i).set.card = 3 := (A.pick i).triple.1
    rw [card_image_of_injective _ Subtype.val_injective,card_biUnion hd']
    simp [he,Nat.mul_comm]
  intro g hg
  obtain ⟨i,hi,hg⟩ := mem_biUnion.mp hg
  refine ⟨i.val,mem_image_of_mem _ hi,?_⟩
  simp only [z,dite_eq_left i.property]
  exact (A.pick i).triple.2 g hg

end QGCT.Quantum.Triples.Layout
