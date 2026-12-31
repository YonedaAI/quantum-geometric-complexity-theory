module

public import QGCT.Quantum.PivotalWeights

/-!
# Thirteen units per entering wire

Every entering wire supports weight at most twelve, except a gate
reading two omitted inputs. Such a gate costs up to sixteen and
recovers three through the available-slot counts.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Pivotal

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Promised (omitted Tags)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {i j l u : Fin (m*m)}
  {g h r s d t : Fin C.size} {w : Wire (m*m) C.size}

variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))

def raw_gates (A : Finset (Gain C (arcInputs m))) : Finset (Wire (m*m) C.size) :=
  (crowded A).image Wire.gate

lemma cap {α : Type} {q c : ℕ} {S : Finset α} {p : α → ℕ}
    (hs : S.card ≤ q) (hp : ∀ i ∈ S, p i ≤ c) : ∑ i ∈ S, p i ≤ q*c := by
  apply (sum_le_sum hp).trans
  rw [sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ hs

variable (v : ↥(omitted A) → Wire (m*m) C.size)
  (he : ∀ i, Tags A i.val (v i)) (hi : Function.Injective v)

include f hm hc he hi

lemma local_count (hw : w ∈ incoming A) :
    (∑ i, if v i ∈ parents C w then weight A i.val else 0) ≤
      12+4*(if w ∈ raw_gates A then 1 else 0) := by
  let S := univ.filter fun i => v i ∈ parents C w
  have hS : S.card ≤ (parents C w).card :=
    card_le_card_of_injOn v (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ e => hi e)
  rw [← sum_filter]
  change (∑ i ∈ S, weight A i.val) ≤ _
  cases w with
  | input a =>
    have h : S.card ≤ 1 := hS.trans (card_singleton _).le
    exact (cap h (fun _ _ => weight_le)).trans (by omega)
  | gate g =>
    have h : S.card ≤ 2 := hS.trans (card_args C g)
    by_cases hu : ∃ i ∈ S, i.val ∈ scarce A
    · obtain ⟨i,hI,hc'⟩ := hu
      have a := lonely f hm hc hc' (he i) hw (mem_filter.mp hI).2
      have h₁ : (S.erase i).card ≤ 1 := by rw [card_erase_of_mem hI];omega
      have h₂ (j) (hj : j ∈ S.erase i) :
          weight A j.val ≤ 2+4*(if g ∈ crowded A then 1 else 0) := by
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact other_weight f hm hc a j.property (fun e => hne (Subtype.ext e)) (he j)
          (mem_filter.mp hj).2
      have h₃ := cap h₁ h₂
      have h₄ := weight_le (A:=A) (i:=i.val)
      rw [← sum_erase_add _ _ hI]
      simp only [raw_gates,mem_image,Wire.gate.injEq,exists_eq_right]
      omega
    push Not at hu
    exact (cap h (fun i h => light (hu i h))).trans (by omega)

lemma boundary_count :
    ∑ i, (incidences A (v i)).card * weight A i.val ≤
      12*(incoming A).card+4*(crowded A).card := by
  have h := sum_le_sum (s:=incoming A) fun _ hw => local_count f hm hc v he hi hw
  rw [sum_comm] at h
  have hu : ((incoming A).filter fun w => w ∈ raw_gates A).card ≤ (crowded A).card :=
    (card_le_card (show _ ⊆ raw_gates A from fun _ hw => (mem_filter.mp hw).2)).trans card_image_le
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_boole,Nat.cast_id] at h
  simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  unfold incidences
  omega

omit he hi in
theorem omissions :
    10*(omitted A).card + (narrow A).card ≤
      13*(incoming A).card + 3*(crowded A).card + 4*((refund A).card+(duplicate A).card) := by
  choose v hv he using fun i : ↥(omitted A) => Promised.tag i.property
  have hi : Function.Injective v := fun i j h => Subtype.ext
    (Promised.unique_tag hm hc f.toFrame (he i) (h.symm ▸ he j))
  have hh := sum_le_sum (s:=univ) fun i _ => low_cost f hm hc i.property (hv i) (he i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id] at hh
  have := boundary_count f hm hc v he hi
  have := subtype_count (A:=A) (refund A)
  have := subtype_count (A:=A) (duplicate A)
  have := crowded_bound A
  omega

end QGCT.Quantum.Pivotal
