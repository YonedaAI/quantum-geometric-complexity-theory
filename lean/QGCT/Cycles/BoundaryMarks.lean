module

public import QGCT.Cycles.BoundaryLiteral

/-!
# A first discrepancy fixes all one-label extensions below the gap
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

namespace Boundary

variable {T U V : Finset α} {i j : α} {c a : Weights α} {b : ℤ} {d : ℕ}

def Thin (c : Weights α) (T : Finset α) := 2*cost c univ<3*2^T.card

theorem First.sign (h : First c T) (hs : Thin c T) : |c T|=1 := by
  have h₀ := h.1
  have ht := cost_mono c (subset_univ T)
  rw [h.cost_eq] at ht
  unfold Thin at hs
  by_contra hn
  have hl : 2≤|c T| := by rw [abs_eq_max_neg] at *;omega
  have hh := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℤ)≤2^T.card)
  have hp : 0<(2:ℤ)^T.card := by positivity
  omega

omit [Fintype α] in
theorem First.affine (h : First c T) (hi : i∉T) :
    Affine T (valAt c (insert i T)) (fun j => c (insert i (T.erase j))) := by
  intro j hj X hX hne
  have h₁ : i≠j := by rintro rfl; contradiction
  have hj' : j∉insert i (T.erase j) := by simp [Ne.symm h₁]
  have he := valAt_insert (U:=X) c hj'
  rw [insert_comm,insert_erase hj] at he
  rw [eq_sub_of_add_eq he.symm |>.symm]
  apply h.2.eq
  · rw [card_insert_of_notMem (notMem_mono (erase_subset _ _) hi),card_erase_add_one hj]
  exact (subset_erase.mpr ⟨hX,hne⟩).trans (subset_insert _ _)

theorem First.small (h : First c T) (hs : Thin c T) (hi : i∉T) :
    Small T (valAt c (insert i T)) (c T) := by
  have hh := cost_mono c (subset_univ (insert i T))
  have he : cost c (insert i T)=∑ X∈T.powerset, score (c T) (valAt c (insert i T) X) := by
    rw [cost_insert c hi]
    apply sum_congr rfl
    intro X hX
    have hn := valAt_insert (U:=X) c hi
    rw [h.2.eq le_rfl (mem_powerset.mp hX)] at hn
    rw [score,hn,add_sub_cancel_left]
  rw [he] at hh
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℤ)≤2)).trans_lt hs

theorem First.valid (h : First c T) (hs : Thin c T) (hi : i∉T) (hu : U⊆T) :
    Valid (c T) (valAt c (insert i T) U) :=
  ((h.affine hi).literal (h.sign hs) (h.small hs hi)).1 U hu

def word (c : Weights α) (T X : Finset α) :=
  univ.filter fun i => if i∈T then i∈X else valAt c (insert i T) X=0

theorem word_mem (hi : i∉T) :
    i∈word c T U ↔ valAt c (insert i T) U=0 := by simp [word,hi]

theorem word_inter (c : Weights α) (hu : U⊆T) : word c T U ∩ T=U := by
  ext i
  by_cases hi : i∈T
  · simp [word,hi]
  simp [hi,notMem_mono hu hi]

def Parametrized (T : Finset α) (w : Finset α → Finset α) (p : α → Option α) :=
  (∀ X⊆T, w X∩T=X) ∧ (∀ i∈T,p i=some i) ∧
  ∀ i, Records T (p i) (fun X => i∈w X)

theorem First.parametrized (h : First c T) (hs : Thin c T) :
    ∃ p, Parametrized T (word c T) p := by
  have he (i : α) : ∃ p, (i∈T → p=some i) ∧ Records T p (fun X => i∈word c T X) := by
    by_cases hi : i∈T
    · refine ⟨some i,fun _ => rfl,fun j h' => by cases h'; exact hi,?_⟩
      intro X _ Y _
      simp [word,hi]
    obtain ⟨p,hp⟩ := ((h.affine hi).literal (h.sign hs) (h.small hs hi)).2
    exact ⟨p,fun hi' => (hi hi').elim,by simpa only [word_mem hi] using hp⟩
  choose p hp hq using he
  exact ⟨p,fun _ hx => word_inter _ hx,hp,hq⟩

end Boundary

end Signed

end Switching

end QGCT.Cycles
