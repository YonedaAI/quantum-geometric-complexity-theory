module

public import QGCT.Catalog.SATDichotomy

/-!
# The exact rank boundary for time–space filtered SAT prefix tables

An arbitrary unbounded divisor of the quadratic scale forces
divergence, with no assumption about uniform SAT. Bounded divisors
leave precisely the original open uniform statement. The proof is
valid over every field.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open Filter

variable (K : Type*) [Field K] (ρ : ℕ → ℕ)

def filtered (m : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) K :=
  .of fun i j => if Pass ρ i.val j.val then 1 else 0

theorem filtered_eq (m : ℕ) : filtered K ρ m = staircase K (threshold ρ) m := by
  ext i j
  simp only [filtered,staircase,Matrix.of_apply,threshold_le]

def Diverges :=
  Tendsto (fun m => (filtered K ρ m).rank) atTop atTop

theorem divergence_iff :
    Diverges K ρ ↔ YonedaAI.UniformGoal ∨ ¬ Quadratic ρ := by
  unfold Diverges
  simp_rw [filtered_eq]
  rw [stair_iff,bounded_iff,uniform_sat,not_and_or]

theorem full (m : ℕ) :
    filtered K Lookup.cap m = grid sat m m K := by
  have h (c n : ℕ) : Pass Lookup.cap c n ↔ Fits sat c n := by
    rw [pass_iff]
    refine ⟨And.left,fun hf => ⟨hf,fun i _ => ?_⟩⟩
    have hc := (cutoff_pos sat n).trans_le ((cutoff_le sat c n).mpr hf)
    exact (ceiling _ i).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hc))
  ext i j
  simp only [filtered,grid,Matrix.of_apply,h]

def reduced (w : ℕ → ℕ) (n : ℕ) := n^2 / (w n+1)

theorem reduced_iff (w : ℕ → ℕ) :
    Quadratic (reduced w) ↔ ∃ b, ∀ n, w n ≤ b := by
  constructor
  · rintro ⟨c,hc⟩
    let H := Finset.range (2*c+1)
    refine ⟨max (2*c) (H.sup w),fun n => ?_⟩
    by_cases hn : n ≤ 2*c
    · exact (Finset.le_sup (f := w) (show n ∈ H from
        Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    apply le_trans _ (le_max_left _ _)
    by_contra! hh
    have hd := Nat.mul_div_le (n^2) (w n+1)
    have hu := Nat.mul_le_mul_right (reduced w n) (show 2*c ≤ w n+1 by omega)
    have he : 2*c * reduced w n ≤ n^2 := hu.trans hd
    have hl := Nat.le_self_pow (by decide : 2 ≠ 0) n
    nlinarith only [hc n,he,hl,hn]
  rintro ⟨b,hb⟩
  refine ⟨b+1,fun n => ?_⟩
  have hr := Nat.mod_lt (n^2) (Nat.succ_pos (w n))
  have hu := Nat.div_add_mod (n^2) (w n+1)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hb n)))
  unfold reduced
  rw [Nat.mul_add,Nat.mul_one]
  exact hu.symm.le.trans (Nat.add_le_add_left hr.le _)

theorem reduced_divergence (w : ℕ → ℕ) :
    Diverges K (reduced w) ↔ YonedaAI.UniformGoal ∨ ∀ b, ∃ n, b < w n := by
  rw [divergence_iff,reduced_iff]
  simp only [not_exists,not_forall,not_le]

theorem unbounded_divisor {w : ℕ → ℕ} (hw : ∀ b, ∃ n, b < w n) :
    Diverges K (reduced w) :=
  (reduced_divergence K w).mpr (Or.inr hw)

theorem linear : Diverges K id := by
  apply (divergence_iff K id).mpr
  right
  rintro ⟨b,hb⟩
  have hh := hb (2*b+2)
  simp only [id] at hh
  nlinarith

end QGCT.Catalog.Split
