module

public import QGCT.Gap.CutCredit
public import QGCT.Gap.CutObstruction

/-!
# Operational consequences of a finite coverage bound

These consequences use one common collection of integral tests.
The binary cost bound permits any auxiliary pools, provided the
same multiset is restored.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Branch

variable {n m b c : ℕ} {ρ : BitString m → BitString n} {r s : ℝ}
  {f : BooleanFunction n} {u : BooleanFunction m} {i : Fin n}

theorem Credit.restored (h : Credit f r) {N : ℕ} {Z : Multiset (Pool n)}
    (hr : Run (binRules n) (N • {∅} + Z) (N • {{f}} + Z) c) :
    (N:ℝ)*r ≤ c := by
  obtain ⟨b,hb,p,hp⟩ := h
  have hu := p.sound hr
  have hz : p.value ∅ = 0 := Nat.eq_zero_of_le_zero
    ((p.cover.mono (Set.empty_subset _)).trans p.free.le)
  simp only [Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,Multiset.sum_add,
    Multiset.sum_nsmul,Multiset.sum_singleton,nsmul_eq_mul,Nat.cast_id,hz,Nat.mul_zero] at hu
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hb)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg N)).trans
  exact_mod_cast (by omega : N*p.value {f} ≤ b*c)

theorem Credit.binary_cost (h : Credit f r) (N : ℕ) : (N:ℝ)*r ≤ binCost {f} N :=
  h.restored ((bin_spec {f} N).right 0)

theorem Credit.lower (h : Credit f r) : Lower {f} r := fun N _ => h.binary_cost N

theorem Credit.family (h : Credit f r) : ∃ (b : ℕ) (_ : 0 < b)
    (Ω : Type) (_ : Fintype Ω) (Q : Ω → Check n),
    Family b f Q ∧ b*r ≤ Fintype.card Ω := by
  obtain ⟨b,hb,p,hp⟩ := h
  obtain ⟨Ω,hΩ,Q,hQ,he⟩ := trim p f
  exact ⟨b,hb,Ω,hΩ,Q,hQ,he.symm ▸ hp⟩

theorem Credit.tests (h : Credit f r) : ∃ (b : ℕ) (_ : 0 < b)
    (Ω : Type) (_ : Fintype Ω) (A : Ω → Pool n),
    b*r ≤ Fintype.card Ω ∧
    (∀ i, Separates (A i) f) ∧ Coverage.Legal (unit Ω) A b ∧
    ∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
      #{j | Violation (A j) o v} ≤ b * binary o := by
  obtain ⟨b,hb,Ω,hΩ,Q,hQ,he⟩ := h.family
  refine ⟨b,hb,Ω,hΩ,fun j => pass (Q j),he,hQ.separates,hQ.legal,?_⟩
  intro o v
  simpa [Violation,pass] using hQ.loss o v

theorem Credit.rank (h : Credit f r) (K : Type*) [DivisionRing K] :
    ∃ (b : ℕ) (_ : 0 < b) (Ω : Type) (_ : Fintype Ω)
      (V : BooleanFunction n → Submodule K (Ω → K)),
      let d := fun S => Module.finrank K (LinearRank.Subspaces.total V S)
      b*r ≤ Fintype.card Ω ∧ d (inputs n) = 0 ∧ d {f} = Fintype.card Ω ∧
      ∀ (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
        (∀ i, v i ∈ S) → d (insert (applyGate o v) S) ≤ d S + b*binary o := by
  obtain ⟨b,hb,Ω,hΩ,Q,hQ,he⟩ := h.family
  exact ⟨b,hb,Ω,hΩ,subspaces K Q,he,hQ.rank K⟩

theorem Credit.adversary (h : Credit f r) (hr : 0 < r)
    {I : Type} [Fintype I] (o : I → Op)
    (v : ∀ j, Fin (signature.Arity (o j)) → BooleanFunction n)
    (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ A, Separates A f ∧ r * violationWeight A o v w ≤ weight o w := by
  obtain ⟨b,hb,Ω,hΩ,Q,hQ,he⟩ := h.family
  have hb' := Nat.cast_pos (α := ℝ) |>.mpr hb
  have hp := (mul_pos hb' hr).trans_le he
  have hne : Nonempty Ω := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hp)
  obtain ⟨A,hA,ha⟩ := hQ.adversary o v w hw
  refine ⟨A,hA,le_of_mul_le_mul_left ?_ hb'⟩
  rw [← mul_assoc]
  have hz : 0 ≤ violationWeight A o v w := sum_nonneg fun i _ =>
    mul_nonneg (hw i) (Coverage.ind_nonneg _)
  exact (mul_le_mul_of_nonneg_right he hz).trans ha

end QGCT.Gap.Slices.Cut.Cover
