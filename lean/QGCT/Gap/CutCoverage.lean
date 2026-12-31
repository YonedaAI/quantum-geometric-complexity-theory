module

public import QGCT.Gap.SupportPrice

/-!
# A charge for the inputs pinned by a restriction

An input counts once a wire uses that input together with either
a smaller pinned input or a nonconstant restricted function. The
charge can increase only at binary gates with a constant restricted
parent. Such a gate disappears from the restricted computation.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {m n : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f g h : BooleanFunction n} {i j : Fin n}

def Live (ρ : BitString m → BitString n) (f : BooleanFunction n) : Prop :=
  ¬∃ b, f ∘ ρ = fun _ => b

def Pinned (ρ : BitString m → BitString n) (i : Fin n) : Prop :=
  ¬Live ρ (fun x => x i)

def Simple (ρ : BitString m → BitString n) : Prop :=
  ∀ i, Live ρ (fun x => x i) → ∃ j, ∀ x, ρ x i = x j

def Started (ρ : BitString m → BitString n) (f : BooleanFunction n) (i : Fin n) : Prop :=
  Live ρ f ∨ ∃ j < i, Pinned ρ j ∧ Uses f j

def paid (ρ : BitString m → BitString n) (S : Pool n) : Finset (Fin n) :=
  univ.filter fun i => Pinned ρ i ∧ ∃ f ∈ S, Uses f i ∧ Started ρ f i

theorem mem_paid : i ∈ paid ρ S ↔ Pinned ρ i ∧ ∃ f ∈ S, Uses f i ∧ Started ρ f i := by
  simp [paid]

theorem charge (hi : Pinned ρ i) (hf : f ∈ S) (hu : Uses f i) (hv : Live ρ f) :
    i ∈ paid ρ S := mem_paid.mpr ⟨hi,f,hf,hu,.inl hv⟩

theorem precedes (hi : Pinned ρ i) (hf : f ∈ S) (hu : Uses f i)
    (hj : Pinned ρ j) (he : j < i) (hv : Uses f j) : i ∈ paid ρ S :=
  mem_paid.mpr ⟨hi,f,hf,hu,.inr ⟨j,he,hj,hv⟩⟩

theorem paid_mono (ρ : BitString m → BitString n) : Monotone (paid ρ) := by
  intro S T h i hi
  obtain ⟨he,f,hf,hu⟩ := mem_paid.mp hi
  exact mem_paid.mpr ⟨he,f,h hf,hu⟩

theorem paid_square (ρ : BitString m → BitString n) (S T : Pool n) :
    (paid ρ (S ∪ T)).card + (paid ρ (S ∩ T)).card ≤ (paid ρ S).card + (paid ρ T).card := by
  rw [← card_union_add_card_inter (paid ρ S) (paid ρ T)]
  apply Nat.add_le_add (card_le_card _) (card_le_card _)
  · intro i hi
    obtain ⟨he,f,(hf|hf),hu⟩ := mem_paid.mp hi
    · exact mem_union_left _ (mem_paid.mpr ⟨he,f,hf,hu⟩)
    exact mem_union_right _ (mem_paid.mpr ⟨he,f,hf,hu⟩)
  exact subset_inter (paid_mono ρ Set.inter_subset_left) (paid_mono ρ Set.inter_subset_right)

@[simp] theorem paid_inputs (ρ : BitString m → BitString n) : paid ρ (inputs n) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨he,_,⟨a,rfl⟩,hu,ha | ⟨j,hj,_,hv⟩⟩ := mem_paid.mp hi
  · exact he ((input_coord hu) ▸ ha)
  exact hj.ne ((input_coord hv).symm.trans (input_coord hu))

@[simp] theorem paid_empty (ρ : BitString m → BitString n) : paid ρ ∅ = ∅ := by
  simp [paid]

theorem fresh (hi : i ∈ paid ρ (insert h S) \ paid ρ S) :
    Pinned ρ i ∧ Uses h i ∧ Started ρ h i ∧ i ∉ paid ρ S := by
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hi
  obtain ⟨he,f,hf,hfi,ha⟩ := mem_paid.mp hu
  rcases hf with rfl | hf
  · exact ⟨he,hfi,ha,hv⟩
  exact (hv (mem_paid.mpr ⟨he,f,hf,hfi,ha⟩)).elim

theorem binary_step (hf : f ∈ S) (hg : g ∈ S)
    (hs : ∀ i, Uses h i → Uses f i ∨ Uses g i)
    (ha : Live ρ h → Live ρ f ∨ Live ρ g) :
    (paid ρ (insert h S)).card ≤ (paid ρ S).card + 1 := by
  have hu {i j : Fin n} (he : i < j) (hi : i ∈ paid ρ (insert h S) \ paid ρ S)
      (hj : j ∈ paid ρ (insert h S) \ paid ρ S) : False := by
    obtain ⟨pi,ui,ai,ni⟩ := fresh hi
    obtain ⟨pj,uj,_,nj⟩ := fresh hj
    have aux {u v : BooleanFunction n} (hu : u ∈ S) (hv : v ∈ S)
        (ti : Uses u i) (tj : Uses v j) (hl : Live ρ h → Live ρ u ∨ Live ρ v)
        (ht : ∀ k, Uses h k → Uses u k ∨ Uses v k) : False := by
      rcases ai with h | ⟨k,hk,pk,uk⟩
      · rcases hl h with lu | lv
        · exact ni (charge pi hu ti lu)
        exact nj (charge pj hv tj lv)
      rcases ht k uk with ku | kv
      · exact ni (precedes pi hu ti pk hk ku)
      exact nj (precedes pj hv tj pk (hk.trans he) kv)
    rcases hs i ui with fi | gi <;> rcases hs j uj with fj | gj
    · exact nj (precedes pj hf fj pi he fi)
    · exact aux hf hg fi gj ha hs
    · exact aux hg hf gi fj (fun h => (ha h).symm) (fun k h => (hs k h).symm)
    exact nj (precedes pj hg gj pi he gi)
  have hl : (paid ρ (insert h S) \ paid ρ S).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases lt_trichotomy i j with he | he | he
    · exact (hu he hi hj).elim
    · exact he
    exact (hu he hj hi).elim
  rw [add_comm]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hl _)

theorem both_live (hf : f ∈ S) (hg : g ∈ S) (lf : Live ρ f) (lg : Live ρ g)
    (hs : ∀ i, Uses h i → Uses f i ∨ Uses g i) :
    (paid ρ (insert h S)).card ≤ (paid ρ S).card := by
  apply card_le_card
  intro i hi
  by_contra he
  obtain ⟨pi,ui,_⟩ := fresh (mem_sdiff.mpr ⟨hi,he⟩)
  rcases hs i ui with fi | gi
  · exact he (charge pi hf fi lf)
  exact he (charge pi hg gi lg)

theorem unary_step (hf : f ∈ S) (hs : ∀ i, Uses h i → Uses f i)
    (ha : Live ρ h → Live ρ f) : (paid ρ (insert h S)).card ≤ (paid ρ S).card := by
  apply card_le_card
  intro i hi
  by_contra he
  obtain ⟨pi,ui,ai,_⟩ := fresh (mem_sdiff.mpr ⟨hi,he⟩)
  rcases ai with la | ⟨j,hj,pj,uj⟩
  · exact he (charge pi hf (hs _ ui) (ha la))
  exact he (precedes pi hf (hs _ ui) pj hj (hs _ uj))

theorem constant_step (ρ : BitString m → BitString n) (S : Pool n) (a : Bool) :
    (paid ρ (insert (fun _ => a) S)).card ≤ (paid ρ S).card := by
  apply card_le_card
  intro i hi
  by_contra he
  obtain ⟨_,⟨_,hu⟩,_⟩ := fresh (mem_sdiff.mpr ⟨hi,he⟩)
  exact hu rfl

end QGCT.Gap.Slices.Cut
