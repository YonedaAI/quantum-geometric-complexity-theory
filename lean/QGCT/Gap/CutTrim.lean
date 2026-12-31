module

public import QGCT.Gap.CutRank

/-!
# Tests separating one specified target from every input

Deleting any tests that miss the target can only decrease every
marginal gate charge. The remaining tests all accept the target.
Their number is the original price of the target.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Branch

variable {n m b c d N : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f : BooleanFunction n} {i : Fin n}

variable {Ω : Type} [Fintype Ω]

def billOf (Q : Ω → Check n) (S : Pool n) := ∑ j, mark (Q j) S

structure Family (b : ℕ) (f : BooleanFunction n) (Q : Ω → Check n) : Prop where
  free : billOf Q (inputs n) = 0
  hit (j) : Q j f
  gate (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) : billOf Q (insert (applyGate o v) S) ≤ billOf Q S + b*binary o

theorem trim (p : Certificate n b) (f : BooleanFunction n) :
    ∃ (Ω : Type) (_ : Fintype Ω) (Q : Ω → Check n), Family b f Q ∧ Fintype.card Ω = p.value {f} := by
  obtain ⟨ι,hι,Q,hQ⟩ := p.cover
  let U := {j // Q j f}
  let V := {j // ¬ Q j f}
  let A := fun j : U => Q j.val
  let B := fun j : V => Q j.val
  have he (S : Pool n) : billOf A S + billOf B S = p.value S := by
    rw [hQ]
    exact Fintype.sum_subtype_add_sum_subtype (fun j => Q j f) (fun j => mark (Q j) S)
  have hb : Monotone (billOf B) := (SumOf.sum B).mono
  refine ⟨U,inferInstance,A,⟨?_,fun j => j.property,?_⟩,?_⟩
  · have := he (inputs n)
    rw [p.free] at this
    omega
  · intro S o v hv
    have hh := hb (Set.subset_insert (applyGate o v) S)
    have hs := p.step S o v hv
    rw [← he,← he] at hs
    omega
  rw [hQ]
  simp only [mark,Set.mem_singleton_iff,exists_eq_left,U,Fintype.card_subtype,card_filter]

variable {Q : Ω → Check n}

def Family.price (h : Family b f Q) : Certificate n b :=
  ⟨billOf Q,SumOf.sum _,h.free,h.gate⟩

theorem Family.target (h : Family b f Q) : billOf Q {f} = Fintype.card Ω := by
  simp [billOf,mark,h.hit]

theorem Family.loss (h : Family b f Q) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) :
    #{j | (∀ i, ¬Q j (v i)) ∧ Q j (applyGate o v)} ≤ b*binary o := by
  have he (j) : mark (Q j) (insert (applyGate o v) (Set.range v)) =
      mark (Q j) (Set.range v) + if (∀ i, ¬Q j (v i)) ∧ Q j (applyGate o v) then 1 else 0 := by
    by_cases hv : ∃ i, Q j (v i)
    · have hn := not_forall_not.mpr hv
      simp [mark,hv,hn]
    have hh := not_exists.mp hv
    simp [mark,hh]
  have hs := h.gate (Set.range v) o v (fun i => Set.mem_range_self i)
  simp only [billOf,he,sum_add_distrib] at hs
  rw [card_filter]
  exact Nat.le_of_add_le_add_left hs

theorem Family.legal (h : Family b f Q) :
    Coverage.Legal (unit Ω) (fun j => pass (Q j)) b := by
  have he (S) : Coverage.value (unit Ω) (fun j => pass (Q j)) S = (billOf Q S:ℝ) := by
    simp [billOf,Coverage.value,Coverage.Weights.total,unit,cast_mark]
  apply Coverage.legal_of_step _ _ (Nat.cast_nonneg _) _ _ (fun _ => zero_lt_one)
  · rw [he,h.free,Nat.cast_zero]
  intro o v
  rw [he,he]
  exact_mod_cast h.price.price.step _ o v (fun i => Set.mem_range_self _)

theorem Family.rank (h : Family b f Q) (K : Type*) [DivisionRing K] :
    let d := fun S => Module.finrank K (LinearRank.Subspaces.total (subspaces K Q) S)
    d (inputs n) = 0 ∧ d {f} = Fintype.card Ω ∧
    ∀ (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
      (∀ i, v i ∈ S) → d (insert (applyGate o v) S) ≤ d S + b*binary o := by
  simp only [dimension]
  exact ⟨h.free,h.target,h.gate⟩

end QGCT.Gap.Slices.Cut.Cover
