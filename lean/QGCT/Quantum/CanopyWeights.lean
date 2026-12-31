module

public import QGCT.Quantum.CanopyForest

/-!
# Charging an exposed tree by the number of distinct labels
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

lemma Crown.input_cost (a : D.Dense k P X Y ρ) (F : D.Crown k P X Y ρ g b T U J) :
    T.card ≤ (U ∩ D.frontline k X Y).card := by
  let _ : Nonempty (Fin C.size) := ⟨g⟩
  choose! r hr w hw using F.leaves
  apply card_le_card_of_injOn r
  · intro i hi
    exact mem_inter.mpr ⟨hr i hi,mem_biUnion.mpr ⟨i,F.labels hi,(hw _ hi).left⟩⟩
  intro i hi j hj h
  exact a.unique_mark (F.labels hi) (F.labels hj) (hw _ hi).left (h.symm ▸ (hw _ hj).left)

/-- One weight per exposed tree, with total weight covered by the
original direct readers. Two trees reaching the same outside gate
have combined weight above the chosen threshold. -/
theorem Zone.weights (a : D.Zone k P X Y ρ W) :
    ∃ w : Fin C.size → ℕ,
      (∑ g ∈ D.tips k P X Y ρ W, w g) ≤ (W ∩ D.frontline k X Y).card ∧
      (∀ g ∈ D.tips k P X Y ρ W, 1 ≤ w g) ∧
      ∀ g ∈ D.tips k P X Y ρ W, ∀ h ∈ D.tips k P X Y ρ W,
        g ≠ h → D.only g = D.only h → ρ+1 ≤ w g + w h := by
  let E := D.tips k P X Y ρ W
  choose! b T U J H using D.wooded_canopy k P X Y ρ W
  have hs {g} (hg : g ∈ E) := (mem_filter.mp hg).1
  refine ⟨fun g => (T g).card,?_,fun _ hg => (H _ (hs hg)).1.pos,?_⟩
  · let Λ := fun g => U g ∩ D.frontline k X Y
    have hd : Set.PairwiseDisjoint ↑E Λ := by
      intro g hg h hh hn
      obtain ⟨f,hf⟩ := H _ (hs hg)
      obtain ⟨l,hl⟩ := H _ (hs hh)
      have hu := f.linked.separate l.linked hn (f.only_exit a.toDense) (l.only_exit a.toDense)
        (fun e => (mem_filter.mp hg).2 (hl e)) (fun e => (mem_filter.mp hh).2 (hf e))
      exact hu.mono inter_subset_left inter_subset_left
    have hu : E.biUnion Λ ⊆ W ∩ D.frontline k X Y :=
      biUnion_subset.mpr fun g hg => inter_subset_inter ((H g (hs hg)).2.trans (filter_subset _ _)) le_rfl
    have ht := card_le_card hu
    rw [card_biUnion hd] at ht
    exact (sum_le_sum fun g hg => (H g (hs hg)).1.input_cost a.toDense).trans ht
  intro g hg h hh hn he
  obtain ⟨f,hf⟩ := H _ (hs hg)
  obtain ⟨l,hl⟩ := H _ (hs hh)
  exact a.tip_large hg hh f l hf hl hn he

lemma pair_cost (hρ : 1 ≤ ρ) (U : Finset (Fin C.size)) (w : Fin C.size → ℕ) (hc : U.card ≤ 2)
    (hp : ∀ g ∈ U, 1 ≤ w g) (hl : ∀ g ∈ U, ∀ h ∈ U, g ≠ h → ρ+1 ≤ w g + w h) :
    ρ*U.card ≤ (ρ-1) + ∑ g ∈ U, w g := by
  by_cases hu : 1 < U.card
  · obtain ⟨g,hg,h,hh,hn⟩ := one_lt_card.mp hu
    have hs : {g,h} ⊆ U := insert_subset hg (singleton_subset_iff.mpr hh)
    have hw := sum_le_sum_of_subset (f:=w) hs
    rw [sum_pair hn] at hw
    have := hl _ hg _ hh hn
    rw [show U.card = 2 by omega]
    omega
  have he : U.card ≤ ∑ g ∈ U, w g := by
    simpa using sum_le_sum hp
  have hq := Nat.mul_le_mul_left ρ (show U.card ≤ 1 by omega)
  by_cases h : U.card = 0
  · rw [h]; simp
  omega

end Frame
end QGCT.Quantum.Residual
