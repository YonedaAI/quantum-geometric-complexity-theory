module

public import QGCT.Quantum.GroveIndependent

/-!
# Direct inputs and the exceptional components

Saturated components with fewer than k internal gates are charged
individually. The remaining components cost at most one additional
link for every k inner gates.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Grove

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

open QGCT.Quantum.Tripod (inner open_layer Preset Redundant)
open QGCT.Quantum.Basin (block peaks links piece_sub connected joined
  separate unique same in_layer not_reserved Leaf Owner Core leaves owners rows
  mem_leaves mem_owners rows_core rows_direct leaves_rows)

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

def terminals (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :=
  (peaks C (inner A k t)).filter fun y =>
    links C (directSet A) (block A k t y) = (block A k t y).card+1 ∧
      (block A k t y).card < k

lemma top (hy : y ∈ terminals A k t) : y ∈ peaks C (inner A k t) := (mem_filter.mp hy).1

lemma in_block (hy : y ∈ terminals A k t) : y ∈ block A k t y :=
  Basin.self (mem_filter.mp (top hy)).1

lemma latest (hy : y ∈ terminals A k t) (hg : g ∈ block A k t y) : g ≤ y :=
  (mem_filter.mp (top hy)).2 _ hg

lemma reserved_user (hy : y ∈ terminals A k t) (e : Feeds C y g) : g ∈ reserved A := by
  by_contra h
  have hg := stays (in_layer (in_block hy)) e h
  have h' : g ∈ inner A k t :=
    mem_sdiff.mpr ⟨hg,fun hd => (mem_filter.mp hd).2 y e⟩
  exact (before e).not_ge (latest hy (joined (in_block hy) h' (Or.inl e)))

lemma scaled (hy : y ∈ peaks C (inner A k t)) :
    k*links C (directSet A) (block A k t y) ≤ (k+1)*(block A k t y).card +
      k*(if y ∈ terminals A k t then 1 else 0) := by
  have h := (Basin.direct_le A _).trans (Basin.upper hy)
  rw [add_mul,one_mul]
  by_cases e : links C (directSet A) (block A k t y) = (block A k t y).card+1
  · rw [e,mul_add,mul_one]
    split
    · omega
    next hn =>
      have : k ≤ (block A k t y).card :=
        le_of_not_gt fun hl => hn (mem_filter.mpr ⟨hy,e,hl⟩)
      omega
  exact (Nat.mul_le_mul_left k (by omega :
    links C (directSet A) (block A k t y) ≤ (block A k t y).card)).trans (by omega)

include f in
theorem direct (k t : ℕ) :
    k*(remainder A k t (directSet A)).card ≤
    k*(inner A k t).card + C.size + k*(terminals A k t).card := by
  let I := inner A k t
  have he : (remainder A k t (directSet A)).card ≤ links C (directSet A) I := by
    refine (occupy _ I (fun g hg => wet (inner_forward f
      (show directSet A ⊆ reserved A from subset_union_left) g hg))).trans (sum_le_sum fun _ _ => ?_)
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  have hh := sum_le_sum (s:=peaks C I) fun _ hy => scaled hy
  unfold links at *
  rw [← mul_sum,← sum_biUnion (separate C I),sum_add_distrib,← mul_sum,← mul_sum,
    ← card_biUnion (separate C I),sum_boole,Basin.partition C I,add_mul,one_mul] at hh
  have hs : I.card ≤ C.size := (card_le_univ _).trans_eq (Fintype.card_fin _)
  exact (Nat.mul_le_mul_left _ he).trans (hh.trans
    (Nat.add_le_add (Nat.add_le_add_left hs _)
      (Nat.mul_le_mul_left k (card_le_card fun _ h => (mem_filter.mp h).2))))

end QGCT.Quantum.Grove
