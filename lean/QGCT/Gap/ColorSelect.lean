module

public import QGCT.Gap.ColorBands

/-!
# Packing all vertices of a stable set in a single rank bit

Take the union of the upward cones of the selected triggers.
Its Boolean indicator and its reflection cannot both hold. The
control bit breaks ties. On the bottom band the resulting monotone
self-dual selector agrees exactly with the union of the cones.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V I : Type} {G : V → V → Prop} [Fintype V] [Fintype I]

namespace Model

variable (M : Model G I) {u v : V} {x y : BitString (arity V I)}

def select (A : Set V) (x : BitString (arity V I)) :=
  M.event A x || (control x && !(M.event A (mirror x)))

def rank (A : Set V) (x : BitString (arity V I)) :=
  M.band x + (M.select A x).toNat

variable {A : Set V}

theorem select_mono (A : Set V) : Monotone (M.select A) := by
  intro x y h
  have hc : control x ≤ control y := h _
  have ht := M.event_mono A (mirror_le h)
  simp only [select,Bool.le_iff_imp,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true']
  apply Or.imp (Bool.le_iff_imp.mp (M.event_mono A h))
  exact And.imp (Bool.le_iff_imp.mp hc)
    (fun hx => Bool.eq_false_iff.mpr fun hy =>
      Bool.false_ne_true (hx.symm.trans (Bool.le_iff_imp.mp ht hy)))

theorem select_dual (hs : Stable G A) : SelfDual (M.select A) := by
  intro x
  have hh (hx : M.event A x = true) (hy : M.event A (mirror x) = true) : False := by
    simp only [event,decide_eq_true_eq] at hx hy
    obtain ⟨u,hu,h₁⟩ := hx
    obtain ⟨v,hv,h₂⟩ := hy
    have ht := mirror_le h₂
    rw [mirror_mirror] at ht
    exact hs _ hu _ hv (M.block_inter (h₁.trans ht))
  simp only [select,mirror_mirror,show control (mirror x) = !(control x) by rfl]
  cases hx : M.event A x <;> cases hy : M.event A (mirror x) <;> cases control x <;>
    first | rfl | exact (hh hx hy).elim

theorem select_low (A : Set V) (hx : M.small x) :
    M.select A x = M.event A x := by simp [select,M.small_control hx]

theorem key_low (h : x ≤ y) (hx : M.small x) (hy : M.small y)
    (he : M.select A x = M.select A y) (hv : v ∈ A) :
    M.key v x = true → M.key v y = true := by
  rw [M.select_low A hx,M.select_low A hy] at he
  simp only [key,extend,hx,hy,ite_true,Bool.not_eq_true',Bool.eq_false_iff]
  intro hx' hy'
  have hvy : M.block v false false ≤ y := by simpa [event] using hy'
  have hh : M.event A x = true := he.trans (decide_eq_true ⟨v,hv,hvy⟩)
  obtain ⟨w,_,h₁⟩ := of_decide_eq_true hh
  rw [M.unique h hy h₁ hvy] at h₁
  exact hx' (by simpa [event] using h₁)

theorem rank_mono (A : Set V) : Monotone (M.rank A) := by
  intro x y h
  apply Nat.add_le_add (M.band_mono h)
  have hh := Bool.le_iff_imp.mp (M.select_mono A h)
  cases hx : M.select A x <;> cases hy : M.select A y <;> simp [hx,hy] at hh ⊢

theorem rank_le (A : Set V) (x : BitString (arity V I)) : M.rank A x ≤ 3 := by
  have := Bool.toNat_le (M.select A x)
  unfold rank band
  split_ifs <;> omega

theorem rank_eq (h : x ≤ y) (he : M.rank A x = M.rank A y) :
    M.band x = M.band y ∧ M.select A x = M.select A y := by
  have hh := Bool.le_iff_imp.mp (M.select_mono A h)
  have hu := M.band_mono h
  unfold rank at he
  cases hx : M.select A x <;> cases hy : M.select A y <;> simp [hx,hy] at hh he ⊢ <;> omega

end Model

end QGCT.Gap.Slices.Colors
