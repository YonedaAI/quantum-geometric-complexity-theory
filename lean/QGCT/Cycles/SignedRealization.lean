module

public import QGCT.Cycles.SignedRows

/-!
# Exact variational characterization of table size

An integer coefficient function on subsets generates a discrepancy
when its nonzero terms generate the corresponding upper set. Its
minimum possible transformed mass equals twice the minimum number
of rows. Padding by identical rows is allowed.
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

variable {n : ℕ} {a c : Weights α} {M : Set α → Prop}

theorem realize_hist (ha : ∀ T, 0≤a T) (hn : ∑ T, a T=(n : ℤ)) :
    ∃ F : Fin n → Finset α, hist F=a := by
  let W := Σ T : Finset α, Fin (a T).toNat
  have hW : Fintype.card W=n := by
    apply Nat.cast_injective (R:=ℤ)
    simp only [W,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum,Int.toNat_of_nonneg (ha _)]
    exact hn
  let e := (Fintype.equivFinOfCardEq hW).symm
  refine ⟨fun i => (e i).1,?_⟩
  funext T
  rw [hist,Fintype.sum_equiv e _ (fun x : W => if x.1=T then (1 : ℤ) else 0)
    (fun _ => rfl),Fintype.sum_sigma]
  rw [sum_eq_single_of_mem T (mem_univ _)]
  · simp [Int.toNat_of_nonneg (ha T)]
  intro x _ hx
  simp [hx]

theorem realize_padded (ha : ∀ T, 0≤a T) (he : ∑ T, a T ≤ (n : ℤ)) :
    ∃ F : Fin n → Finset α, ∀ T, hist F T=a T + if T=∅ then (n : ℤ)-∑ U, a U else 0 := by
  let b := fun T => a T + if T=∅ then (n : ℤ)-∑ U, a U else 0
  have hb (T) : 0≤b T := by
    unfold b
    apply add_nonneg (ha T)
    split
    · exact sub_nonneg.mpr he
    exact le_rfl
  have hn : ∑ T, b T=(n : ℤ) := by
    simp [b,Finset.sum_add_distrib]
  obtain ⟨F,hF⟩ := realize_hist hb hn
  exact ⟨F,fun T => congrFun hF T⟩

theorem realize_difference (ha : ∑ T, a T=0) (hn : mass a ≤ 2*(n : ℤ)) :
    ∃ f g : Fin n → α → Bool, difference f g=a := by
  let A := fun T => max (a T) 0
  let B := fun T => max (-a T) 0
  have he (T) : A T-B T=a T := by unfold A B; omega
  have hm (T) : A T+B T=|a T| := by
    unfold A B
    rw [abs_eq_max_neg]
    omega
  have ht : ∑ T, A T=∑ T, B T := by
    rw [← sub_eq_zero,← Finset.sum_sub_distrib]
    simpa only [he] using ha
  have hh : ∑ T, A T+∑ T, B T ≤ 2*(n : ℤ) := by
    rw [← Finset.sum_add_distrib]
    simpa only [hm,mass] using hn
  obtain ⟨F,hF⟩ := realize_padded (a:=A) (n:=n) (fun _ => le_max_right _ _) (by omega)
  obtain ⟨G,hG⟩ := realize_padded (a:=B) (n:=n) (fun _ => le_max_right _ _) (by omega)
  refine ⟨read F,read G,?_⟩
  funext T
  rw [difference,row_read,row_read,hF,hG,ht,add_sub_add_right_eq_sub,he]

/-- The number is the common table size before tensor induction or rank pricing. -/
def Presents (M : Set α → Prop) (n : ℕ) :=
  ∃ f g : Fin n → α → Bool, differs (tables f g)=M

theorem presents_iff : Presents M n ↔
    ∃ c : Weights α, c ∅=0 ∧ Generates c M ∧ mass (transform c) ≤ 2*(n : ℤ) := by
  constructor
  · rintro ⟨f,g,rfl⟩
    refine ⟨coeffs f g,coeffs_empty _ _,generates_coeffs f g,?_⟩
    rw [coeffs,involution]
    simpa using difference_mass f g
  rintro ⟨c,hc,hg,hn⟩
  have hs : ∑ T, transform c T=0 := by rw [← transform_empty,involution,hc]
  obtain ⟨f,g,hf⟩ := realize_difference hs hn
  have he : coeffs f g=c := by rw [coeffs,hf,involution]
  have hd := generates_coeffs f g
  rw [he] at hd
  exact ⟨f,g,funext fun S => propext ((hd S).trans (hg S).symm)⟩

end Signed

end Switching

end QGCT.Cycles
