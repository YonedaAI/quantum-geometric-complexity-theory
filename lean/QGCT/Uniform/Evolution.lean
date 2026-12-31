module

public import QGCT.Uniform.Algebra
import Mathlib.Data.Set.Finite.List

/-!
# A common obstruction for an entire algebra of time evolutions

For a computable bound on the generating interactions, the kth power
is supported in the diagonal cone away from the finitely many input
and output lengths below k. The finite rows and columns that were
removed contribute only a compact correction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM Filter Metric
open scoped Classical

namespace QGCT.Uniform.Cone

def short (k : ℕ) := (detect {x | x.length < k}).observable

theorem short_compact (k : ℕ) : IsCompactOperator (short k) := by
  apply finite_rows_compact
  filter_upwards [(List.finite_length_le Bool k).compl_mem_cofinite] with x hx
  have h : ¬ x.length < k := fun h => hx h.le
  intro v
  simp [short,detect_value,h]

def trim (k : ℕ) (V : Operator) : Operator :=
  V - (short k).comp V - (V - (short k).comp V).comp (short k)

theorem trim_compact (k : ℕ) (V : Operator) : IsCompactOperator (V - trim k V) := by
  rw [show V - trim k V = (short k).comp V + (V - (short k).comp V).comp (short k) by
    unfold trim; abel]
  exact ((short_compact k).comp_clm V).add ((short_compact k).clm_comp (V - (short k).comp V))

theorem trim_entry (k : ℕ) (V : Operator) (x y : Word) :
    trim k V (ket x) y =
      if x.length < k ∨ y.length < k then 0 else V (ket x) y := by
  let W := V - (short k).comp V
  change W (ket x) y - W (short k (ket x)) y = _
  unfold short
  rw [detect_ket]
  simp only [Set.mem_ofPred_eq]
  by_cases hx : x.length < k
  · simp [hx]
  simp only [hx,ite_false,map_zero,false_or]
  change (V (ket x) y - short k (V (ket x)) y) - 0 = _
  by_cases hy : y.length < k <;> simp [short,detect_value,hy]

namespace Bound

variable (B : Bound)

theorem trim_supported {V : Operator} {k : ℕ} (h : B.steps k V) :
    Supported (scale B.g) (trim k V) := by
  intro x y hf
  rw [trim_entry]
  split
  · rfl
  next ht =>
    rw [not_or] at ht
    apply h
    rcases hf with ⟨hl,hh⟩|⟨hl,hh⟩
    · exact Or.inl ⟨hl,(B.mono.monotone_iterate_of_le_map (B.grow _) (le_of_not_gt ht.1)).trans_lt hh⟩
    exact Or.inr ⟨hl,(B.mono.monotone_iterate_of_le_map (B.grow _) (le_of_not_gt ht.2)).trans_lt hh⟩

theorem included : (B.dynamics : Set Operator) ⊆ Envelope (scale B.g) := by
  apply closure_mono
  rintro V ⟨k,h⟩
  exact ⟨trim k V,B.trim_supported h,trim_compact k V⟩

theorem common_obstruction :
    ∃ Q ∈ P encBits, ∃ A ⊆ Q, A ∈ E encBits ∧ A ∉ P encBits ∧
      ∀ V ∈ B.dynamics, essential (bracket A V) ≤ essential (bracket Q V) := by
  obtain ⟨Q,hq,A,ha,he,hp,h⟩ := obstruction (scale_computable B.effective)
  exact ⟨Q,hq,A,ha,he,hp,fun V hv => h V (B.included hv)⟩

def evolve (H : Operator) (t : ℝ) := NormedSpace.exp ((-Complex.I * (t:ℂ)) • H)

theorem dynamical_obstruction :
    ∃ Q ∈ P encBits, ∃ A ⊆ Q, A ∈ E encBits ∧ A ∉ P encBits ∧
      ∀ H : Operator, Supported B.g H → ∀ t : ℝ,
        essential (bracket A (evolve H t)) ≤ essential (bracket Q (evolve H t)) := by
  obtain ⟨Q,hq,A,ha,he,hp,h⟩ := B.common_obstruction
  exact ⟨Q,hq,A,ha,he,hp,fun _ hh _ => h _ (B.exp_mem (B.local_mem hh) _)⟩

end Bound
end QGCT.Uniform.Cone
