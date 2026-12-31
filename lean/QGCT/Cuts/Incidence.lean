module

public import QGCT.Cuts.Mass

/-!
# The change of an average between successive subset sizes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

variable {X : Type*} [DecidableEq X] {U M B D : Finset X} {x : X}
variable {F : Finset (Finset X)} {v : Finset X → ℝ} {δ : ℝ}

theorem incidences (R : Finset X) (i : ℕ) (g : Finset X → ℝ) :
    ∑ A ∈ powersetCard i R, ∑ y ∈ R \ A, g (insert y A) =
      ((i:ℝ)+1)*∑ B ∈ powersetCard (i+1) R, g B := by
  have hh : ((i:ℝ)+1)*∑ B ∈ powersetCard (i+1) R, g B =
      ∑ B ∈ powersetCard (i+1) R, ∑ _y ∈ B, g B := by
    rw [mul_sum]
    apply sum_congr rfl
    intro B hb
    rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp hb).2,Nat.cast_add,Nat.cast_one]
  rw [hh,sum_sigma' (σ := fun _ => X),sum_sigma' (σ := fun _ => X)]
  refine sum_bij' (fun a _ => ⟨insert a.2 a.1,a.2⟩) (fun a _ => ⟨a.1.erase a.2,a.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨A,y⟩ ha
    simp only [mem_sigma,mem_powersetCard,mem_sdiff] at ha ⊢
    exact ⟨⟨insert_subset ha.2.1 ha.1.1,by rw [card_insert_of_notMem ha.2.2,ha.1.2]⟩,
      mem_insert_self _ _⟩
  · rintro ⟨B,y⟩ hb
    simp only [mem_sigma,mem_powersetCard,mem_sdiff] at hb ⊢
    exact ⟨⟨(erase_subset _ _).trans hb.1.1,by rw [card_erase_of_mem hb.2,hb.1.2]; omega⟩,
      hb.1.1 hb.2,notMem_erase _ _⟩
  · rintro ⟨A,y⟩ ha
    simp only [mem_sigma,mem_sdiff] at ha
    simp only [erase_insert ha.2.2]
  rintro ⟨B,y⟩ hb
  simp only [mem_sigma] at hb
  simp only [insert_erase hb.2]

def flux (R : Finset X) (g : Finset X → ℝ) (A : Finset X) :=
  ∑ y ∈ R \ A, (g (insert y A) - g A)

theorem flux_sum (R : Finset X) (i : ℕ) (g : Finset X → ℝ) :
    ∑ A ∈ powersetCard i R, flux R g A =
      ((i:ℝ)+1)*(∑ B ∈ powersetCard (i+1) R, g B) -
        ((R.card-i:ℕ):ℝ)*∑ A ∈ powersetCard i R, g A := by
  simp only [flux,sum_sub_distrib]
  rw [incidences]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro A ha
  obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,he]

theorem flux_layer (R : Finset X) {i : ℕ} (hi : i < R.card) (g : Finset X → ℝ) :
    layer R i (flux R g) = ((R.card-i:ℕ):ℝ)*(layer R (i+1) g - layer R i g) := by
  have hh : (R.card.choose (i+1):ℝ)*(i+1) = R.card.choose i * ((R.card-i:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq R.card i
  have ha : (R.card.choose i:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi.le).ne'
  have hb : (R.card.choose (i+1):ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  rw [layer,flux_sum,layer,layer]
  field_simp
  linear_combination (∑ B ∈ powersetCard (i+1) R, g B) * hh

end QGCT.Cuts
