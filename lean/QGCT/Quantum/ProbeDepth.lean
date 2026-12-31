module

public import QGCT.Quantum.ProbePaths
public import QGCT.BooleanSemantics.BinaryDepth
public import Cslib.Computability.Circuit.Depth

/-!
# A cubic path bound and binary depth with arbitrary sharing

All paths are counted with their argument slots. Binary branching permits
at most 2^d paths to any output of depth d. For De Morgan circuits even
the unary NOT gates can be excluded from the depth.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits QGCT.BooleanSemantics

namespace QGCT.Quantum

variable {n m t : ℕ} {σ : Signature}

namespace IndexProbe

variable (C : Circuit σ n 1) {J A : Type} [Fintype A] (F : A → IndexProbe n J)

/-- Number of input occurrences after recursively expanding a wire. -/
def paths (w : Wire n C.size) : ℕ := C.program.trace (addPaths σ) (fun _ => 1) w

lemma paths_gate (g : Fin C.size) :
    paths C (.gate g) = ∑ a, paths C ((C.program.lines g).wires a) :=
  C.program.trace_gate _ _ g

lemma sum_leaves (hd : Disjoint F) (w : Wire n C.size) :
    (∑ p, (F p).leaves C w) ≤ paths C w := by
  cases w with
  | input i =>
    simp only [paths,leaves,Program.trace_input,← card_filter,card_le_one]
    exact fun _ hp _ hq => hd i _ _ (mem_filter.mp hp).2 (mem_filter.mp hq).2
  | gate g =>
    simp only [leaves_gate,paths_gate]
    rw [sum_comm]
    exact sum_le_sum fun a _ => sum_leaves hd ((C.program.lines g).wires a)
termination_by w.rank
decreasing_by subst w; exact C.program.rank_lt_of_lines_eq g rfl a

theorem paths_le (δ : Interpretation σ ℕ)
    (hδ : ∀ g, ∀ x : Fin (σ.Arity (C.program.lines g).op) → ℕ,
      (∑ a, 2 ^ x a) ≤ 2 ^ δ (C.program.lines g).op x)
    (w : Wire n C.size) :
    paths C w ≤ 2 ^ C.program.trace δ (fun _ => 0) w := by
  cases w with
  | input i => simp [paths]
  | gate g =>
    rw [paths_gate,C.program.trace_gate]
    exact (sum_le_sum fun a _ => paths_le δ hδ ((C.program.lines g).wires a)).trans (hδ g _)
termination_by w.rank
decreasing_by subst w; exact C.program.rank_lt_of_lines_eq g rfl a

private lemma pair (a b : ℕ) : 2^a + 2^b ≤ 2^(max a b + 1) := by
  rw [pow_succ,mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left a b))
    (Nat.pow_le_pow_right (by decide) (le_max_right a b))

private lemma binary (k : ℕ) (hk : k ≤ 2) (x : Fin k → ℕ) :
    (∑ a, 2^x a) ≤ 2^(Fin.foldl k (fun z a => max z (x a)) 0 + 1) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · simp
  · simp [Fin.foldl_succ]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  · simpa [Fin.foldl_succ,Fin.sum_univ_two] using pair (x 0) (x 1)

theorem paths_le_depth (hr : ∀ g, σ.Arity (C.program.lines g).op ≤ 2) :
    paths C (C.outputs 0) ≤ 2 ^ C.depth := by
  have h := paths_le C (depthInterpretation fun _ => 1)
    (fun g => binary _ (hr g)) (C.outputs 0)
  apply h.trans
  apply Nat.pow_le_pow_right (by decide)
  have h' := C.outputDepths_le_depth 0
  unfold Circuit.outputDepths Program.wireDepths at h'
  rw [Function.comp_apply] at h'
  cases he : C.outputs 0 <;> rw [he] at h' <;> exact h'

theorem paths_le_binary (C : Circuit Boolean.signature n 1) :
    paths C (C.outputs 0) ≤ 2 ^ binaryDepth C := by
  apply paths_le C binaryGates _ (C.outputs 0)
  intro g
  generalize (C.program.lines g).op = op
  intro x
  cases op with
  | const _ => simp [Boolean.signature,binaryGates]
  | not => simp [Boolean.signature,binaryGates]
  | and | or =>
    change (∑ a : Fin 2, 2^x a) ≤ 2^(max (x 0) (x 1) + 1)
    rw [Fin.sum_univ_two]
    exact pair _ _

end IndexProbe

open IndexProbe

variable {C : Circuit σ (m*m) 1} {I : Interpretation σ Bool}

theorem hamiltonian_paths (ht : 2 ≤ t) (hm : 3*t ≤ m)
    (hc : C.Computes I (single (directedHamiltonian m)))
    (hr : ∀ g, σ.Arity (C.program.lines g).op ≤ 2) :
    t^3 + 2*t ≤ 4 * paths C (C.outputs 0) := by
  obtain ⟨X⟩ := Pivot.split_exists hm
  have : Nonempty (↥X.A × ↥X.B) := X.nonempty (by omega)
  have hk : t^2 ≤ Fintype.card (↥X.A × ↥X.B) := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,X.first,pow_two]
    exact Nat.mul_le_mul_left _ X.second
  have hj : 2 ≤ Fintype.card (↥X.A × ↥X.B) := by
    exact le_trans (show 2 ≤ t^2 by nlinarith) hk
  have hl := sum_le_sum (s := univ) (fun p _ => (X.diagram.probes p).leaf_bound C I
    hj hc (X.diagram.reads p) hr)
  rw [sum_const,card_univ,Fintype.card_coe,X.third,smul_eq_mul,← mul_sum] at hl
  apply le_trans _ (Nat.mul_le_mul_left 4 (sum_leaves C _ X.diagram.disjoint _))
  apply le_trans _ hl
  rw [mul_add,pow_succ,Nat.mul_comm 2 t,Nat.mul_comm (t^2)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _

theorem hamiltonian_depth (ht : 2 ≤ t) (hm : 3*t ≤ m)
    (hc : C.Computes I (single (directedHamiltonian m)))
    (hr : ∀ g, σ.Arity (C.program.lines g).op ≤ 2) :
    t^3 + 2*t ≤ 4 * 2 ^ C.depth :=
  (hamiltonian_paths ht hm hc hr).trans (Nat.mul_le_mul_left _ (paths_le_depth C hr))

theorem hamiltonian_binary_depth {C : Circuit Boolean.signature (m*m) 1}
    (ht : 2 ≤ t) (hm : 3*t ≤ m)
    (hc : C.Computes Boolean.interpretation (single (directedHamiltonian m))) :
    t^3 + 2*t ≤ 4 * 2 ^ binaryDepth C :=
  (hamiltonian_paths ht hm hc (deMorgan_arities C)).trans
    (Nat.mul_le_mul_left _ (paths_le_binary C))

end QGCT.Quantum
