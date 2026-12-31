module

public import QGCT.Quantum.ReclaimLone

/-!
# The weighted count of omitted inputs

Each omitted input has an injectively chosen first-layer mark. Its
incidences with entering wires pay six each. An extra reader pays
four more, or a unique entering wire pays four. At most one input
per entering wire needs this latter contribution. A merge of two
gates never needs it.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Reclaim

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Ports
open QGCT.Quantum.Promised (omitted Tags)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {i j l : Fin (m*m)}
  {g h r s : Fin C.size} {w : Wire (m*m) C.size}

def scarce (A : Finset (Gain C (arcInputs m))) :=
  (omitted A \ refund A).filter (fun i => (incidences A (.input i)).card = 1)

lemma scarce_count (hm : 30 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (f : Rigid A) :
    (scarce A).card+(narrow A).card ≤ (incoming A).card := by
  classical
  choose v hv using fun i : ↥(scarce A) => card_eq_one.mp (mem_filter.mp i.property).2
  have e (i : ↥(scarce A)) : v i ∈ incoming A ∧ Wire.input i.val ∈ parents C (v i) :=
    mem_filter.mp (show v i ∈ incidences A (.input i.val) by rw [hv i];simp)
  have lone (i : ↥(scarce A)) {g} (h : v i = .gate g) : Lone A i.val g := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp (mem_filter.mp i.property).1
    exact ⟨hi,hn,(hv i).trans (by rw [h])⟩
  have hi : Function.Injective v := by
    intro i j he
    apply Subtype.ext
    cases h : v i with
    | input t =>
      have h₁ := (e i).2
      have h₂ := (e j).2
      rw [h,parents,mem_singleton] at h₁
      rw [← he,h,parents,mem_singleton] at h₂
      exact Wire.input.inj (h₁.trans h₂.symm)
    | gate g => exact (lone i h).unique hm hc f (lone j (he.symm.trans h))
  have hs : univ.image v ⊆ incoming A \ narrow A :=
    image_subset_iff.mpr fun i _ => mem_sdiff.mpr ⟨(e i).1,
      fun h => (mem_filter.mp h).2 _ (e i).2⟩
  have hh := card_le_card hs
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at hh
  exact (Nat.add_le_add_right hh _).trans_eq (card_sdiff_add_card_eq_card (narrow_sub A))

lemma incidence_count (v : ↥(omitted A) → Wire (m*m) C.size) (hv : Function.Injective v) :
    ∑ i, (incidences A (v i)).card ≤ 2*(incoming A).card := by
  let I (w : Wire (m*m) C.size) := univ.filter fun i => v i ∈ parents C w
  have h (w) : (I w).card ≤ 2 := by
    have ht : (I w).card ≤ (parents C w).card :=
      card_le_card_of_injOn v (fun i hi => (mem_filter.mp hi).2)
        (fun _ _ _ _ e => hv e)
    apply ht.trans
    cases w with
    | input i => simp [parents]
    | gate g => exact card_args C g
  have he : (∑ i, ∑ w ∈ incoming A, if v i ∈ parents C w then 1 else 0) =
      ∑ w ∈ incoming A, ∑ i, if v i ∈ parents C w then 1 else 0 := sum_comm
  simp only [sum_boole,Nat.cast_id] at he
  exact he.le.trans ((sum_le_sum fun w _ => h w).trans_eq (by simp [mul_comm]))

lemma subtype_count (X : Finset (Fin (m*m))) :
    (∑ i : ↥(omitted A), if i.val ∈ X then 1 else 0) ≤ X.card := by
  simp only [sum_boole,Nat.cast_id]
  exact card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ h => Subtype.ext h)

theorem omissions (hm : 30 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (f : Rigid A) :
    10*(omitted A).card+4*(narrow A).card ≤ 16*(incoming A).card+4*(refund A).card := by
  choose v hv he using fun i : ↥(omitted A) => Promised.tag i.property
  have hi : Function.Injective v := by
    intro i j h
    exact Subtype.ext (Promised.unique_tag hm hc f.toFrame (he i) (h.symm ▸ he j))
  have h (i : ↥(omitted A)) : 10 ≤ 6*(incidences A (v i)).card+
      4*(if i.val ∈ refund A then 1 else 0)+4*(if i.val ∈ scarce A then 1 else 0) := by
    have h₁ := occurs (hv i)
    by_cases h₂ : i.val ∈ refund A
    · rw [ite_eq_left h₂];omega
    by_cases h₃ : (incidences A (v i)).card = 1
    · rw [raw hm hc f i.property (he i) h₂] at h₃
      have h₄ : i.val ∈ scarce A := mem_filter.mpr ⟨mem_sdiff.mpr ⟨i.property,h₂⟩,h₃⟩
      rw [ite_eq_left h₄];omega
    omega
  have hh := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id] at hh
  have := scarce_count hm hc f
  have := incidence_count v hi
  have := subtype_count (A:=A) (refund A)
  have := subtype_count (A:=A) (scarce A)
  omega

end QGCT.Quantum.Reclaim
