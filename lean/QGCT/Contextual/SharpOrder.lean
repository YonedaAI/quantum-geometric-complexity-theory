module

public import QGCT.Contextual.Diagonal
public import QGCT.BooleanSemantics.BalancedFunctions

/-!
# Linear growth is attained even with exact measurements and unit cost

Nested tests check whether a table can be synthesized using fewer than
2^i gates. Two synthesized operands can be combined with one additional
gate, so at most one previously passed test fails. Balanced hard tables
witness the full charge.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Contextual

variable {n m : ℕ}

def level (n k : ℕ) : Pool n :=
  {f | ∃ a : ℕ, Synthesis interpretation (inputs n) {f} a ∧ a < 2^k}

theorem level_free (n k : ℕ) : inputs n ⊆ level n k :=
  fun _ hf => ⟨0, Synthesis.of_mem hf, Nat.two_pow_pos _⟩

theorem level_mono {k l : ℕ} (h : k ≤ l) : level n k ⊆ level n l :=
  fun _ ⟨a,ha,hu⟩ => ⟨a, ha, hu.trans_le (Nat.pow_le_pow_right (by decide) h)⟩

theorem level_step (k : ℕ) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (h : ∀ j, v j ∈ level n k) : applyGate o v ∈ level n (k+1) := by
  have hp := Nat.two_pow_pos k
  cases o with
  | const x => exact ⟨1, Synthesis.const x, by rw [pow_succ]; omega⟩
  | not =>
    obtain ⟨a,ha,hu⟩ := h 0
    exact ⟨a+1, ha.not, by rw [pow_succ]; omega⟩
  | and =>
    obtain ⟨a,ha,hu⟩ := h 0
    obtain ⟨b,hb,hv⟩ := h 1
    exact ⟨a+b+1, ha.and hb, by rw [pow_succ]; omega⟩
  | or =>
    obtain ⟨a,ha,hu⟩ := h 0
    obtain ⟨b,hb,hv⟩ := h 1
    exact ⟨a+b+1, ha.or hb, by rw [pow_succ]; omega⟩

def ladder (n m : ℕ) := diagonal (fun i : Fin m => level n i.val)

theorem ladder_free (n m : ℕ) : (ladder n m).charge (inputs n) = 0 := by
  rw [ladder, diagonal_charge]
  simp [level_free]

theorem ladder_step (s : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (h : ∀ j, v j ∈ s) : (ladder n m).charge (insert (applyGate o v) s) ≤
      (ladder n m).charge s + 1 := by
  rw [ladder, diagonal_step]
  apply Nat.add_le_add_left
  rw [card_le_one]
  intro i hi j hj
  have hs (k : Fin m) (hk : s ⊆ level n k.val) :=
    level_step k.val o v (fun l => hk (h l))
  obtain ⟨hi₁,hi₂⟩ := (mem_filter.mp hi).2
  obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp hj).2
  rcases lt_trichotomy i j with hl | he | hl
  · exact (hj₂ (level_mono (Nat.succ_le_of_lt hl) (hs i hi₁))).elim
  · exact he
  · exact (hi₂ (level_mono (Nat.succ_le_of_lt hl) (hs j hj₁))).elim

theorem ladder_full {f : BooleanFunction n} (hf : 2^m ≤ complexity interpretation (single f)) :
    (ladder n m).charge {f} = m := by
  rw [ladder, diagonal_charge]
  have he (i : Fin m) : ¬ ({f} : Pool n) ⊆ level n i.val := by
    intro h
    obtain ⟨a,ha,hu⟩ := Set.singleton_subset_iff.mp h
    exact (hf.trans ha.complexity_le).not_gt <| hu.trans_le
      (Nat.pow_le_pow_right (by decide) i.isLt.le)
  simp [he]

lemma exponential {k : ℕ} (hk : 6 ≤ k) : 8*k ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem exact_linear_examples (k : ℕ) (hk : 6 ≤ k) :
    ∃ f : BooleanFunction (2*k+1), BooleanSemantics.IsBalancedTable f ∧
      (ladder (2*k+1) k).charge {f} = k := by
  obtain ⟨_,f,_,hf,_,_,hc⟩ := BooleanSemantics.exists_balanced_separation (n := 2*k) (by omega)
  refine ⟨f,hf,ladder_full (le_trans ?_ hc.le)⟩
  rw [Nat.le_div_iff_mul_le (by omega), two_mul, pow_add]
  exact Nat.mul_le_mul_left _ (by linarith only [exponential hk])

end QGCT.Contextual
