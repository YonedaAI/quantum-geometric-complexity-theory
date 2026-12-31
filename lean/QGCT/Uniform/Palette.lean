module

public import QGCT.Uniform.Classification
public import CslibFrontier.Computability.Complexity.Classes.Immune.PriorityDiagonal
public import CslibFrontier.Computability.Complexity.Classes.Ladner.Stages
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# A finite coloring seen in full by every infinite P set

This specializes CSLib's priority diagonal construction to any fixed
positive number of colors. Each color is decidable in deterministic
single exponential time. Every infinite polynomial-time language meets
each one, even after removing finitely many words.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Cslib.Complexity.Ladner

namespace QGCT.Uniform.Palette

def ready (m e n : ℕ) : Bool :=
  decide (runIndexed (e / m) (word n) n = ([eBit true], true))

def stage (m : ℕ) := PriorityDiagonal.act (ready m)

def color (m : ℕ) (x : Word) := (stage m (index x) - 1) % m

def cell (m i : ℕ) := {x | color m x = i}

theorem stage_poly (m : ℕ) : ComputableInPolyTime (stage m) encUnary encUnary := by
  apply PriorityDiagonal.computableInPolyTime_act
  unfold ready
  fun_prop

theorem cell_E (m i : ℕ) : cell m i ∈ E encBits := by
  have := stage_poly m
  simpa only [decide_eq_true_eq,cell,color] using setOf_index_mem_E_of_computableInPolyTime
    (sel := fun n => decide ((stage m n - 1) % m = i)) (by fun_prop)

theorem cell_decidable (m i : ℕ) : IsDecidable (cell m i) encBits :=
  isDecidable_of_mem_EXP (E_subset_EXP (cell_E _ _))

theorem hit {m i : ℕ} (hi : i < m) {A : Set Word} (ha : A ∈ P encBits) (hinf : A.Infinite) :
    ∃ x ∈ A, x ∈ cell m i := by
  have hm : 0 < m := by omega
  have hs (j n : ℕ) : ready m (m*j+i) n =
      decide (runIndexed j (word n) n = ([eBit true],true)) := by
    have hj : (m*j+i)/m = j := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt hi,zero_add]
    simp only [ready,hj]
  obtain ⟨j,n,hx,he⟩ := PriorityDiagonal.exists_act_mem_of_P hs ha hinf
  refine ⟨word n,hx,?_⟩
  change (PriorityDiagonal.act (ready m) (index (word n)) - 1) % m = i
  rw [index_word,he,Nat.add_sub_cancel,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]

theorem hit_infinite {m i : ℕ} (hi : i < m) {A : Set Word}
    (ha : A ∈ P encBits) (hinf : A.Infinite) : (A ∩ cell m i).Infinite := by
  intro hfin
  obtain ⟨x,⟨hx,hx'⟩,hc⟩ := hit hi (diff_mem_P ha hfin.mem_P) (hinf.sdiff hfin)
  exact hx' ⟨hx,hc⟩

end QGCT.Uniform.Palette
