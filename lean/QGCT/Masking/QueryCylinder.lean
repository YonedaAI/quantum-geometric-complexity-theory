module

public import QGCT.Masking.QueryMinimum

/-!
# Sharpness of the support and one-sided query bounds

A cylinder fixes t entries of a truth table. The read algorithm with
one query per fixed address recognizes its membership exactly. Thus
the cardinality correction for arbitrary comparison classes is sharp.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments
open scoped Classical

namespace Coherent.Table

variable {n t : ℕ}

def cylinder (g : BooleanFunction n) (S : Finset (BitString n)) :=
  (Sᶜ.powerset).image (flipSet g)

theorem difference_flip (g : BooleanFunction n) (T : Finset (BitString n)) :
    differenceSet g (flipSet g T) = T := by
  ext x
  by_cases h : x ∈ T <;> simp [differenceSet,flipSet,h]

theorem cylinder_card (g : BooleanFunction n) (S : Finset (BitString n)) :
    #(cylinder g S) = 2^(#Sᶜ) := by
  have hi : Function.Injective (flipSet g) := Function.LeftInverse.injective (difference_flip g)
  rw [cylinder,card_image_of_injective _ hi,card_powerset]

theorem mem_cylinder (g f : BooleanFunction n) (S : Finset (BitString n)) :
    f ∈ cylinder g S ↔ ∀ x ∈ S, f x = g x := by
  constructor
  · intro h x hx
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    have hn : x ∉ T := fun h => mem_compl.mp (mem_powerset.mp hT h) hx
    simp [flipSet,hn]
  intro h
  refine mem_image.mpr ⟨differenceSet g f,mem_powerset.mpr ?_,?_⟩
  · intro x hx
    exact mem_compl.mpr (fun hs => (mem_filter.mp hx).2 (h x hs))
  funext x
  simp only [flipSet,differenceSet,mem_filter,mem_univ,true_and]
  cases f x <;> cases g x <;> decide

theorem cylinder_read (g : BooleanFunction n) (S : Finset (BitString n)) :
    ∃ E : Experiment n (#S), ∀ f, E.accept f = if f ∈ cylinder g S then 1 else 0 := by
  let e : BitString n ≃ Fin (2^n) := Fintype.equivFinOfCardEq (rows n)
  let R := classifier e (cylinder g S)
  have hd : DependsOn R (↑(S.image e) : Set (Fin (2^n))) := by
    intro a b he
    have hh : (encode e).symm a ∈ cylinder g S ↔ (encode e).symm b ∈ cylinder g S := by
      rw [mem_cylinder,mem_cylinder]
      have hx (x) (h : x ∈ S) : (encode e).symm a x = (encode e).symm b x :=
        he (e x) (mem_image_of_mem _ h)
      exact ⟨fun h x hs => (hx x hs).symm.trans (h x hs),
        fun h x hs => (hx x hs).trans (h x hs)⟩
    exact decide_eq_decide.mpr hh
  have hu := exact_read e hd
  rw [card_image_of_injective _ e.injective] at hu
  obtain ⟨E,hE⟩ := hu
  exact ⟨E,fun f => by simpa only [R,classifier_encode] using hE f⟩

theorem support_sharp (ht : t ≤ 2^n) :
    ∃ E : Experiment n t, 2^t * #{g | 0 < E.accept g} = 2^(2^n) ∧
      ∀ g, E.accept g = 0 ∨ E.accept g = 1 := by
  obtain ⟨S,_,he⟩ := exists_subset_card_eq (s := (univ : Finset (BitString n)))
    (show t ≤ _ by simpa only [card_univ,rows] using ht)
  subst t
  let g := fun _ : BitString n => false
  obtain ⟨E,hE⟩ := cylinder_read g S
  have hh : ({u | 0 < E.accept u} : Finset _) = cylinder g S := by
    ext u
    by_cases h : u ∈ cylinder g S <;> simp [hE,h]
  refine ⟨E,?_,fun f => by rw [hE]; split <;> simp⟩
  rw [hh,cylinder_card,← pow_add,add_comm,free_count]

theorem coordinate_read (a : BitString n) :
    ∃ E : Experiment n 1, ∀ f, E.accept f = if f a then 1 else 0 := by
  let g := fun _ : BitString n => true
  have he := cylinder_read g {a}
  rw [card_singleton] at he
  obtain ⟨E,hE⟩ := he
  exact ⟨E,fun f => by simpa [mem_cylinder,g] using hE f⟩

theorem panel_upper (S : Finset (BitString n)) :
    ∃ P : Panel n S, P.budget = #S ∧
      ∀ f g, (∃ a ∈ S, f a ≠ g a) → P.detects f g := by
  choose E hE using (fun i : S => coordinate_read i.val)
  let P : Panel n S := ⟨fun _ => 1,E,fun _ => 1,fun _ => zero_lt_one⟩
  refine ⟨P,by simp [Panel.budget,P],?_⟩
  intro f g h
  obtain ⟨a,ha,hne⟩ := h
  refine ⟨⟨a,ha⟩,?_⟩
  change 1 ≤ |(E ⟨a,ha⟩).accept f - (E ⟨a,ha⟩).accept g|
  rw [hE,hE]
  cases hf : f a <;> cases hg : g a <;> simp [hf,hg] at hne <;> norm_num [hf,hg]

end Coherent.Table

end QGCT.Masking
