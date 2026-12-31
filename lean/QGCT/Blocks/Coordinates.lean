module

public import QGCT.Blocks.Clifford

/-!
# The four directions in a spin block

The central powers times 1, J, B, JB are ordered by word length.
A new pair of directions enters at each positive length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

open QGCT.Torsion Module

namespace QGCT.Blocks

variable (x : ℕ → ℝ)

def axes : Fin 4 → Chain := ![1,J,B x,J * B x]

def coordinate (k : ℕ) (r : Fin 4) := axes x r * Z x ^ k

def entry (n : ℕ) := coordinate x (n/4) ⟨n%4,by omega⟩

def initial (N : ℕ) :=
  Submodule.span ℂ (Set.range (fun i : Fin N => entry x i))

theorem split_entry (k : ℕ) (r : Fin 4) :
    entry x (4*k+r.val) = coordinate x k r := by
  have he : (⟨(4*k+r.val)%4,by omega⟩ : Fin 4) = r := Fin.ext (by dsimp; omega)
  rw [entry,he,show (4*k+r.val)/4 = k by omega]

theorem entry_mem {N n : ℕ} (h : n < N) : entry x n ∈ initial x N :=
  Submodule.subset_span ⟨⟨n,h⟩,rfl⟩

theorem coord_mem {N k : ℕ} {r : Fin 4} (h : 4*k+r.val < N) :
    coordinate x k r ∈ initial x N := by
  rw [← split_entry]
  exact entry_mem x h

theorem affordable (k : ℕ) (r : Fin 4) (L : ℕ) (h : 4*k+r.val < 2*L+1) :
    coordinate x k r ∈ words (spins x) L := by
  have hz := power (marked_Z x) k
  have hj := marked_J x
  have hb := marked_B x
  have hjb := join hj hb
  unfold coordinate
  fin_cases r
  · change 1 * Z x ^ k ∈ _
    rw [one_mul]
    exact increase (by simp at h; omega : 2*k ≤ L) hz
  · have hu := join hj hz
    exact increase (by simp at h; omega : 1+2*k ≤ L) hu
  · have hu := join hb hz
    exact increase (by simp at h; omega : 1+2*k ≤ L) hu
  · have hu := join hjb hz
    exact increase (by simp at h; omega : 1+1+2*k ≤ L) hu

theorem affordable_space (L : ℕ) : initial x (2*L+1) ≤ words (spins x) L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact affordable x _ _ L (by dsimp; omega)

theorem nested {m n : ℕ} (h : m ≤ n) : initial x m ≤ initial x n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact entry_mem x (i.isLt.trans_le h)

instance finite_initial (N : ℕ) : Module.Finite ℂ (initial x N) :=
  Module.Finite.span_of_finite ℂ (Set.finite_range _)

theorem initial_le (N : ℕ) : finrank ℂ (initial x N) ≤ N := by
  have h := Fintype.card_range_le (fun i : Fin N => entry x i.val)
  rw [Fintype.card_fin] at h
  exact (finrank_span_le_card _).trans (by rw [Set.toFinset_card]; exact h)

end QGCT.Blocks
