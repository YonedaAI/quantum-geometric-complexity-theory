module

public import QGCT.Masking.QueryVectorSelect

/-!
# Transfer of both shared resources with no bound on output arity
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

def Promised (m : ℕ) (F : BitString n → BitString j) := ∀ i, Tree m 1 (wire F i)

theorem Local.promised (h : Local m F) (hm : m≤n) : Promised m F :=
  fun i => h.tree hm i

theorem Promised.pick (h : Promised m F) (hm : m≤n) (i : Option (Fin j)) :
    Tree m 1 (line F i) := by
  cases i with
  | some i => exact h i
  | none =>
    obtain ⟨P⟩ := chart_of_le hm
    exact Tree.fixed (P:=P) (fun _ _ _ => rfl) _

theorem Comparison.line (h : Comparison k (v^n) (1/b^n) y δ F G) (hb : 0<b)
    (i : Option (Fin j)) : Parallel.panel k v b n (Parallel.line F i) (Parallel.line G i) := by
  cases i with
  | some i => exact h.panel i
  | none =>
    refine ⟨(precise_iff ..).mpr (fun _ _ _ => rfl),tested_of_edits ?_⟩
    rw [show Noise.edits (Parallel.line F none) (Parallel.line G none)=0 by
      simp [Parallel.line,Noise.edits],Nat.cast_zero,mul_zero,zero_div]
    positivity

def Views (k : ℕ) (v b u a : ℝ) (F G : BitString n → BitString j) :=
  Comparison k (v^n) (1/b^n) (u^n) (1/a^n) F G

def Mode.Retained (π : Mode) (A W : ℕ → ℕ) (α : ℝ) (k : ℕ) (v b u a : ℝ) :=
  ∀ F G : Sequences W, (∀ᶠ n in atTop, Promised (width α n) (G n) ∧
    Views k v b u a (F n) (G n)) → (π.Small A F ↔ π.Small A G)

/-- A large list of repeated labels has negligible complexity by itself.
Its length plays no role in the positive theorem. -/
theorem Mode.positive (π : Mode) (hA : Base A) (W : ℕ → ℕ)
    (hα : 0<α) (hl : α<1) (hv : 1<v) (hb : (2:ℝ)^α ≤ b) (hh : 2≤v*b ∨ 4≤k)
    (u a : ℝ) : π.Retained A W α k v b u a := by
  intro F G he
  have hp := rows_small hα hv hb hh
  have hr (i : Pick W) : Fits A (fun n => π.scalar (line (F n) (i n))) ↔
      Fits A (fun n => π.scalar (line (G n) (i n))) := by
    apply π.retains hα hl hA hv hb hh
    filter_upwards [he] with n hn
    exact ⟨hn.1.pick (within hl.le n) _,Comparison.line hn.2 (lt_of_lt_of_le (by positivity) hb) _⟩
  constructor
  · apply π.from_lines hA G F _ (fun i => (hr i).mp)
    filter_upwards [he,hp] with n hn hu
    exact (Comparison.symm hn.2).count hu
  apply π.from_lines hA F G _ (fun i => (hr i).mpr)
  filter_upwards [he,hp] with n hn hu
  exact Comparison.count hn.2 hu

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
