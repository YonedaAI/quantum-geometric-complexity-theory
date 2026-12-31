module

public import QGCT.Gap.IsolationBinary

/-!
# A direct sum with every nonconstant Boolean function

Under binary cost an independent seven-bit disjunction
always adds eleven gates. This applies with arbitrary
numbers of irrelevant inputs, either value at zero, and
arbitrary negations in both programs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {e : Vertex ⊕ Fin r ≃ Fin n} {R : BitString r → Prop}
  {i j l h : Vertex} {p q : Row} {s t a b : BitString r}

variable {B : First P f e}

variable {g : Wire r}

local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Masking (shift)

theorem nonstatic_values (h : ¬ Static g) (b : Bool) : ∃ a, g a = b := by
  by_contra! hn
  exact h ⟨!b,by funext a; have hh := hn a; revert hh; cases g a <;> cases b <;> decide⟩

theorem joined_program (e : Vertex ⊕ Fin r ≃ Fin n) {p : Program signature r k}
    (hp : g ∈ available interpretation p) :
    ∃ q : Program signature n (k+11), joined e g ∈ available interpretation q ∧
      ∀ w, q.cost w = p.cost w + 3*w .and + 8*w .or := by
  obtain ⟨t,ht,hc⟩ := construct (U:={g}) e (Set.singleton_subset_iff.mpr hp)
  have hu : seven ∘ left e ∈ available interpretation t := ht (Or.inl (Set.mem_singleton _))
  have hv : g ∘ right e ∈ available interpretation t :=
    ht (Or.inr ⟨g,Set.mem_singleton _,rfl⟩)
  obtain ⟨q,_,hq,hw⟩ := join_wire t hu hv
  exact ⟨q,hq,fun w => by rw [hw,hc]; omega⟩

theorem joined_upper (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) :
    binarySize (joined e g) ≤ binarySize g + 11 := by
  obtain ⟨_,p,hp,hc⟩ := optimum g
  obtain ⟨q,hq,hw⟩ := joined_program e hp
  apply (binary_le hq).trans
  rw [hw,hc]
  change binarySize g + 3*1 + 8*1 ≤ binarySize g + 11
  omega

theorem joined_low (e : Vertex ⊕ Fin r ≃ Fin n) (hg : g (ground r) = false)
    (ha : ∃ a, g a = true) :
    binarySize g + 11 ≤ binarySize (joined e g) := by
  obtain ⟨_,p,hp,hb⟩ := optimum (joined e g)
  have h : ∃ x, joined e g x = true :=
    ⟨install e (pair 6 3) (ground r),by simp [show seven (pair 6 3) = true by decide]⟩
  obtain ⟨Q,hQ,hc⟩ := present (joined_shows e hg).zero h hp
  exact (joined_lower hg ha hQ (signed_lower g)).trans (hc.trans hb.le)

theorem reorient (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) (a : BitString r) :
    joined e (g ∘ shift a) = joined e g ∘ shift (install e (ground 7) a) := by
  funext x
  have hl : left e (shift (install e (ground 7) a) x) = left e x := by
    funext i
    simp [left,shift,ground]
  have hr : right e (shift (install e (ground 7) a) x) = shift a (right e x) := by
    funext i
    simp [right,shift]
  simp [joined,hl,hr]

theorem joined_exact (e : Vertex ⊕ Fin r ≃ Fin n) (hg : ¬ Static g) :
    binarySize (joined e g) = binarySize g + 11 := by
  refine le_antisymm (joined_upper e g) ?_
  obtain ⟨a,ha⟩ := nonstatic_values hg false
  obtain ⟨b,hb⟩ := nonstatic_values hg true
  have hl : (g ∘ shift a) (ground r) = false := by
    rwa [Function.comp_apply,show shift a (ground r) = a by funext j; simp [shift,ground]]
  have hh := joined_low e hl ⟨shift a b,by simp [shift_cancel,hb]⟩
  rwa [reorient,translated,translated] at hh

theorem joined_size (e : Vertex ⊕ Fin r ≃ Fin n) (hg : ¬ Static g) :
    binarySize g + 11 ≤ complexity interpretation (Cslib.Circuits.single (joined e g)) ∧
    complexity interpretation (Cslib.Circuits.single (joined e g)) ≤
      complexity interpretation (Cslib.Circuits.single g) + 11 := by
  refine ⟨(joined_exact e hg).symm.le.trans (ordinary _),?_⟩
  rw [← optimalPrice_singleton,← optimalPrice_singleton]
  obtain ⟨p,hp⟩ := poolCost_spec ({g} : Pool r)
  obtain ⟨q,hq,_⟩ := joined_program e (hp (Set.mem_singleton _))
  exact poolCost_le q (Set.singleton_subset_iff.mpr hq)

theorem joined_batch (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) (N : ℕ) :
    batchCost {joined e g} N + N/2 ≤ batchCost {g} N + N*11 := by
  have h := batch e {g} N
  have hu : {seven ∘ left e} ∪ {g ∘ right e} = augment e {g} := by
    rw [augment,extend,Set.image_singleton]
  let S := augment e {g}
  let v := fun i : Fin 2 => if i.val = 0 then seven ∘ left e else g ∘ right e
  have hv (i) : v i ∈ S := by unfold S; rw [← hu]; unfold v; split <;> simp
  have hp : {joined e g} ⊆ insert (applyGate .or v) S :=
    Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  have hh := (gate_run S .or v hv).trans (discard_run hp)
  have hr := (produces_iff.mp (batchCost_spec S N)).trans (hh.smul N)
  have he := batchCost_le (produces_iff.mpr hr)
  unfold S at he
  omega

theorem joined_price (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) :
    maximumPrice {joined e g} ≤ maximumPrice {g} + 21/2 := by
  let S := augment e {g}
  let v := fun i : Fin 2 => if i.val = 0 then seven ∘ left e else g ∘ right e
  have hv (i) : v i ∈ S := by
    unfold S augment extend v
    rw [Set.image_singleton]
    split <;> simp
  have hp : {joined e g} ⊆ insert (applyGate .or v) S :=
    Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  obtain ⟨b,hb,p,hp'⟩ := maximumPrice_attained {joined e g}
  have hh : p.value {joined e g} ≤ p.value S + b := (p.mono hp).trans (p.step _ _ _ hv)
  have hc := (price_le_maximum p hb S).trans (price e {g})
  rw [← hp']
  have hu : (p.value {joined e g}:ℝ)/b ≤ (p.value S:ℝ)/b + 1 := by
    rw [← div_self (show (b:ℝ) ≠ 0 by positivity),← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)
  linarith only [hu,hc]

end QGCT.Gap.PairTests.Isolation
