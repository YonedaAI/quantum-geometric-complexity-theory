module

public import QGCT.Cycles.BoundaryMarks

/-!
# Marginals of the weighted parity table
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

variable {w : Finset α → Finset α} {p : α → Option α}

def model (T : Finset α) (w : Finset α → Finset α) (b : ℤ) (U : Finset α) :=
  ∑ X∈T.powerset, kernel U (w X) * ((-1)^X.card*b)

theorem local_kernel (Y A V : Finset α) :
    (-1:ℤ)^Y.card * ∑ U∈V.powerset, (if Y⊆U then kernel U A else 0) =
      if A∩V=Y then 1 else 0 := by
  simp only [eq_comm (a:=A∩V)]
  rw [← kernel_square Y (A∩V)]
  have hh : V.powerset=univ.filter fun U => U⊆V := by ext; simp
  rw [hh,Finset.sum_filter,Finset.mul_sum]
  apply sum_congr rfl
  intro U _
  by_cases hu : U⊆V <;> by_cases hy : Y⊆U <;> simp [kernel,subset_inter_iff,hu,hy]

theorem model_value (T : Finset α) (w : Finset α → Finset α) (b : ℤ) (V Y : Finset α) :
    (-1:ℤ)^Y.card * valAt (model T w b) V Y =
      ∑ X∈T.powerset, if w X∩V=Y then (-1)^X.card*b else 0 := by
  have he : valAt (model T w b) V Y =
      ∑ X∈T.powerset, (∑ U∈V.powerset, if Y⊆U then kernel U (w X) else 0)*((-1)^X.card*b) := by
    simp_rw [Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro U _
    by_cases hy : Y⊆U <;> simp [model,hy]
  rw [he,Finset.mul_sum]
  apply sum_congr rfl
  intro X _
  rw [← mul_assoc,local_kernel]
  split <;> simp

theorem model_mem {Y : Finset α} (hn : valAt (model T w b) V Y≠0) :
    ∃ X⊆T, w X∩V=Y := by
  have hh := model_value T w b V Y
  by_contra! he
  have hz : ∑ X∈T.powerset, (if w X∩V=Y then (-1)^X.card*b else 0)=0 :=
    sum_eq_zero fun X hx => ite_eq_right (he _ (mem_powerset.mp hx))
  exact (mul_ne_zero (by simp) hn) (hh.trans hz)

omit [Fintype α] in
theorem Parametrized.recover (hw : Parametrized T w p) (ht : T⊆V) (hu : U⊆T) :
    w U ∩ V ∩ T=U := by rw [inter_assoc,inter_eq_right.mpr ht,hw.1 U hu]

omit [Fintype α] in
theorem Parametrized.project_inj (hw : Parametrized T w p) (ht : T⊆V)
    (hu : U⊆T) {X : Finset α} (hx : X⊆T) (he : w U∩V=w X∩V) : U=X :=
  by rw [← hw.recover ht hu,he,hw.recover ht hx]

theorem Parametrized.one_term (hw : Parametrized T w p) (ht : T⊆V)
    (hu : U⊆T) (b : ℤ) :
    (-1:ℤ)^(w U∩V).card * valAt (model T w b) V (w U∩V) = (-1)^U.card*b := by
  rw [model_value,sum_eq_single_of_mem U (mem_powerset.mpr hu),ite_eq_left rfl]
  intro X hx hn
  exact ite_eq_right (fun he => hn (hw.project_inj ht (mem_powerset.mp hx) hu he))

theorem Parametrized.own_value (hw : Parametrized T w p) (hu : U⊆T) (b : ℤ) :
    valAt (model T w b) T U=b := by
  have hh := hw.one_term Subset.rfl hu b
  rw [hw.1 U hu] at hh
  exact mul_left_cancel₀ (by simp : (-1:ℤ)^U.card≠0) hh

theorem Parametrized.nonsplit (hw : Parametrized T w p) (ht : T⊆V)
    {X Y : Finset α} (hx : valAt (model T w b) V X≠0)
    (hy : valAt (model T w b) V Y≠0) (he : X∩T=Y∩T) : X=Y := by
  obtain ⟨U,hu,rfl⟩ := model_mem hx
  obtain ⟨Z,hz,rfl⟩ := model_mem hy
  rw [hw.recover ht hu,hw.recover ht hz] at he
  rw [he]


def replica (c : Weights α) (T : Finset α) := model T (word c T) (c T)

theorem First.replicates (h : First c T) (hs : Thin c T) (hu : U⊆T) :
    valAt c T U=valAt (replica c T) T U := by
  obtain ⟨_,hw⟩ := h.parametrized hs
  exact (h.2.eq le_rfl hu).trans (hw.own_value hu _).symm

theorem First.extend_base (h : First c T) (hs : Thin c T) (hi : i∉T) (hu : U⊆T) :
    valAt c (insert i T) U=valAt (replica c T) (insert i T) U := by
  obtain ⟨_,hw⟩ := h.parametrized hs
  have ht := subset_insert i T
  by_cases hx : i∈word c T U
  · rw [(word_mem hi).mp hx]
    symm
    by_contra hn
    obtain ⟨X,hX,hx'⟩ := model_mem hn
    have he := hw.recover ht hX
    rw [hx',inter_eq_left.mpr hu] at he
    subst X
    exact hi (hu (hx' ▸ mem_inter.mpr ⟨hx,mem_insert_self _ _⟩))
  have hv := (h.valid hs hi hu).resolve_left (mt (word_mem hi).mpr hx)
  have hh := hw.one_term ht hu (c T)
  have he : word c T U ∩ insert i T=U := by
    apply Eq.trans _ (hw.1 U hu)
    ext j
    simp only [mem_inter,mem_insert]
    by_cases he : j=i
    · subst j
      simp [hx]
    simp [he]
  rw [he] at hh
  rw [hv]
  exact (mul_left_cancel₀ (by simp : (-1:ℤ)^U.card≠0) hh).symm

theorem First.extend (h : First c T) (hs : Thin c T) (hi : i∉T) (hu : U⊆insert i T) :
    valAt c (insert i T) U=valAt (replica c T) (insert i T) U := by
  have hx : U.erase i ⊆ T := by
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    exact (mem_insert.mp (hu hj')).resolve_left hne
  by_cases hh : i∈U
  · have he := h.extend_base hs hi hx
    rw [valAt_insert c hi,valAt_insert (replica c T) hi,h.replicates hs hx,
      insert_erase hh] at he
    exact add_left_cancel he
  rw [erase_eq_of_notMem hh] at hx
  exact h.extend_base hs hi hx

end Boundary

end Signed

end Switching

end QGCT.Cycles
