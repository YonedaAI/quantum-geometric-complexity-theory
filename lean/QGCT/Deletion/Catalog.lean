module

public import QGCT.Deletion.Propagation
public import QGCT.First.Minor

/-!
# The exact catalog threshold by local contradictions alone
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

open Uniform.Search
variable {c m i : ℕ}

def Hit (i m : ℕ) := ∃ x : Word, x.length ≤ m ∧ Detects (base i) x

theorem hit_iff (i m : ℕ) : Hit i m ↔ ¬Matches sat m i := by
  change _ ↔ ¬ (∀ x : Word, x.length ≤ m → Right (base i) x)
  rw [exact_at]
  simp only [Hit,not_forall,exists_prop,not_not]

theorem masked (c m : ℕ) : (∀ i : Fin c, Hit i.val m) ↔ ¬Fits sat c m := by
  simp only [hit_iff,Fits,not_exists]

theorem cutoff_test (c m : ℕ) : c < cutoff sat m ↔ ∀ i : Fin c, Hit i.val m := by
  rw [masked,←cutoff_le,not_le]

theorem actual (m : ℕ) : IsGreatest {c | ∀ i : Fin c, Hit i.val m} (cutoff sat m - 1) := by
  have hp := cutoff_pos sat m
  refine ⟨(cutoff_test _ m).mp (by omega),?_⟩
  intro c hc
  have := (cutoff_test c m).mpr hc
  omega

theorem return_zero (c m : ℕ) : chance sat c m = 0 ↔ ∀ i : Fin c, Hit i.val m := by
  rw [zero_iff,masked]

theorem fixed_catalog :
    YonedaAI.UniformGoal ↔ ∀ c, ∃ m, ∀ i : Fin c, Hit i.val m := by
  simp only [fixed_test,return_zero]

theorem per_index :
    YonedaAI.UniformGoal ↔ ∀ i, ∃ x : Word, Detects (base i) x := by
  rw [fixed_catalog]
  constructor
  · intro h i
    obtain ⟨m,hm⟩ := h (i+1)
    obtain ⟨x,_,hx⟩ := hm ⟨i,by omega⟩
    exact ⟨x,hx⟩
  intro h c
  choose x hx using h
  let d (i : Fin c) := (x i.val).length
  exact ⟨univ.sup d,fun i => ⟨_,le_sup (f:=d) (mem_univ i),hx _⟩⟩

theorem finite_hit (i : ℕ) (hi : i+1 < 2^161) : Hit i 4 := by
  have hc : i+1 < cutoff sat 4 := hi.trans_le First.four_lower
  exact (cutoff_test _ _).mp hc ⟨i,Nat.lt_succ_self i⟩

theorem fresh (h : cutoff sat m < cutoff sat (m+1)) :
    ∃ i, Matches sat m i ∧ ∃ x : Word, x.length = m+1 ∧
      ¬Right (base i) x ∧ Detects (base i) x := by
  obtain ⟨i,hi⟩ := at_cutoff sat m
  have hn := (hit_iff _ _).mp ((cutoff_test _ _).mp h i)
  change ¬∀ x : Word, x.length ≤ m+1 → Right (base i.val) x at hn
  push Not at hn
  obtain ⟨x,hx,hf⟩ := hn
  have hm : m < x.length := lt_of_not_ge (fun hle => hf (hi x hle))
  exact ⟨i.val,hi,x,by omega,hf,shortest hf (fun y hy => hi y (by omega))⟩
end QGCT.Deletion
