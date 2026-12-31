module

public import QGCT.Masking.QueryPairsUniform
public import QGCT.Masking.NoiseLowCost
public import QGCT.Masking.NoisePatchPrice

/-!
# Integrating Boolean coordinate differences at two resource measures

Pin all unused coordinates to the same zero wire. Restoring bit i
requires its coordinate difference, that pinning wire, one AND and
one XOR. The same accounting works for maximum submodular price.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments QGCT.Voting QGCT.Batch
open Cslib.Circuits.Boolean (interpretation)
open scoped Classical

namespace Coherent.Pairs

open Noise (oneBit diff)

variable {n : ℕ}

def axis (x : BooleanFunction n) (i : Fin n) := diff x (oneBit i)

def score (x : BooleanFunction n) := maximumPrice {x}

theorem pin_pool (S : Finset (Fin n)) : poolCost (coordinates (Noise.clip S)) ≤ 1 := by
  obtain ⟨_,q,hq,_,hu⟩ := (Synthesis.const (s := inputs n) false) 0 .empty (inputs_subset_available _)
  apply le_trans _ (by simpa using hq)
  apply poolCost_le q
  rintro _ ⟨i,rfl⟩
  by_cases hi : i ∈ S
  · simpa [hi] using (inputs_subset_available q (I := interpretation) (show
      (fun x : BitString n => x i) ∈ inputs n from ⟨i,rfl⟩))
  simpa [Noise.clip,hi] using (hu (Set.mem_singleton (fun _ => false)))

theorem pin_gate (S : Finset (Fin n)) : complexity interpretation (Noise.clip S) ≤ 1 := by
  obtain ⟨p,hp⟩ := poolCost_spec (coordinates (Noise.clip S))
  have hw (i : Fin n) : ∃ w, ∀ x, p.trace interpretation x w = Noise.clip S x i :=
    mem_available.mp (hp (show (fun x => Noise.clip S x i) ∈ coordinates (Noise.clip S) from ⟨i,rfl⟩))
  choose w hw using hw
  exact le_trans (complexity_le_of_computes ⟨p,w⟩ (fun x => funext fun i => hw i x)) (pin_pool S)

theorem pin_size (S : Finset (Fin n)) (f : BooleanFunction n) :
    size (f ∘ Noise.clip S) ≤ 1 + size f :=
  (complexity_comp_le (I := interpretation) (Noise.clip S) (single f)).trans
    (Nat.add_le_add_right (pin_gate S) _)

theorem pin_price (S : Finset (Fin n)) (f : BooleanFunction n) :
    score (f ∘ Noise.clip S) ≤ 1 + score f := by
  apply (maximum_singleton (Noise.clip S) f).trans
  exact add_le_add_left ((maximum_cost _).trans (by exact_mod_cast pin_pool S)) _

theorem bit_gate (i : Fin n) (f : BooleanFunction n) :
    score (fun x => x i && f x) ≤ score f + 1 := by
  let u : Fin 2 → BooleanFunction n := ![fun x => x i,f]
  let φ : BitString n → BitString 2 := fun x j => u j x
  let op : BooleanFunction 2 := fun x => x 0 && x 1
  have hh : size op ≤ 1 :=
    ((Synthesis.of_mem (s := inputs 2) ⟨0,rfl⟩).and (Synthesis.of_mem ⟨1,rfl⟩)).complexity_le
  have hi : score (fun x => x i) ≤ 0 := (maximum_complexity _).trans (by
    exact_mod_cast (Synthesis.of_mem (s := inputs n) (f := fun x => x i) ⟨i,rfl⟩).complexity_le)
  apply (maximum_singleton φ op).trans
  apply add_le_add _ ((maximum_complexity op).trans (by exact_mod_cast hh))
  apply (maximum_range u).trans
  rw [Fin.sum_univ_two]
  exact add_le_of_nonpos_left hi

theorem steps (x : BooleanFunction n) (S : Finset (Fin n)) :
    size (x ∘ Noise.clip S) ≤ 1 + ∑ i ∈ S, (size (axis x i) + 6) ∧
    score (x ∘ Noise.clip S) ≤ 1 + ∑ i ∈ S, (score (axis x i) + 6) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : x ∘ Noise.clip ∅ = fun _ => x (origin n) := by
      funext y
      exact congrArg x (funext fun i => by simp [Noise.clip,origin])
    rw [he,sum_empty,sum_empty,add_zero,add_zero]
    have hh : size (fun _ : BitString n => x (origin n)) ≤ 1 :=
      (Synthesis.const (s := inputs n) _).complexity_le
    exact ⟨hh,(maximum_complexity _).trans (by exact_mod_cast hh)⟩
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    constructor
    · apply (Noise.clip_cost x S i hi).trans
      apply (Nat.add_le_add_right (Nat.add_le_add ih.1 (pin_size S (axis x i))) _).trans
      omega
    change score (fun y => x (Noise.clip (insert i S) y)) ≤ _
    rw [Noise.clip_insert x S i hi]
    apply (Noise.combine_price _ _).trans
    have hh := (bit_gate i (axis x i ∘ Noise.clip S)).trans
      (add_le_add_left (pin_price S (axis x i)) _)
    apply (add_le_add_left (add_le_add ih.2 hh) _).trans
    exact le_of_eq (by ring)

theorem integrate (x : BooleanFunction n) :
    size x ≤ 1 + ∑ i, (size (axis x i) + 6) ∧
    score x ≤ 1 + ∑ i, (score (axis x i) + 6) := by
  have he : x ∘ Noise.clip univ = x := by funext y; exact congrArg x (by funext; simp)
  simpa only [he] using steps x univ

end Coherent.Pairs

end QGCT.Masking
