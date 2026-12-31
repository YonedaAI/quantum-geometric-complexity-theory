module

public import QGCT.Quantum.BasinToll

/-!
# Fully occupied blocks and the total charge

The coefficient is determined by the components that saturate every
available slot with either an internal wire or a direct reader. There
is no tree hypothesis on the shared circuit.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Basin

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

open QGCT.Quantum.Tripod (inner)

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

lemma filled (hy : y ∈ terminals A k t) (hg : g ∈ block A k t y) :
    (slots C (directSet A ∪ block A k t y) g).card = 2 := by
  let H := block A k t y
  let D := directSet A
  have h₀ : 2*H.card ≤ links C (D ∪ H) H := by
    have hd : Disjoint D H :=
      disjoint_left.mpr fun _ h e => not_reserved e (mem_union_left _ h)
    have he : links C (D ∪ H) H = links C D H + links C H H := by
      rw [links,links,links,← sum_add_distrib]
      apply sum_congr rfl
      intro r hr
      rw [slots,slots,slots,filter_union,
        card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]
    rw [he]
    have := (full hy).1
    have hc := connected (mem_filter.mp (top hy)).1
    change H.card ≤ links C H H + 1 at hc
    change links C D H = H.card+1 at this
    omega
  by_contra hne
  have h₁ : links C (D ∪ H) H < ∑ _g ∈ H, 2 :=
    sum_lt_sum (fun _ _ => slot_bound _ _) ⟨g,hg,lt_of_le_of_ne (slot_bound _ _) hne⟩
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm H.card] at h₁
  exact h₁.not_ge h₀

lemma both (hy : y ∈ terminals A k t) (hg : g ∈ block A k t y) :
    ∃ a ∈ directSet A ∪ block A k t y, ∃ b ∈ directSet A ∪ block A k t y,
      Feeds C a g ∧ Feeds C b g ∧ Pair C g (.gate a) (.gate b) := by
  obtain ⟨a,ha,b,hb,e⟩ := one_lt_card.mp ((filled hy hg).symm ▸ (by decide : 1 < 2))
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  exact ⟨a,ha,b,hb,ea,eb,(Tripod.open_layer (in_layer hg)).binary.both ea eb
    (fun he => e (Wire.gate.inj he))⟩

include f

lemma excess (hy : y ∈ peaks C (inner A k t)) :
    cost A (block A k t y) ≤ 6*(block A k t y).card +
      3*(if y ∈ terminals A k t then 1 else 0) := by
  split
  next h =>
    have := lower f h
    have := direct_le A (block A k t y)
    have := upper hy
    unfold cost
    omega
  next h => exact le_of_not_gt fun hl => h (mem_filter.mpr ⟨hy,by omega⟩)

theorem terminal_cost (k t : ℕ) :
    4*(remainder A k t (directSet A)).card+(remainder A k t (reserved A)).card ≤
    6*(inner A k t).card+3*(terminals A k t).card := by
  let I := inner A k t
  have inc (X : Finset (Fin C.size)) (hX : X ⊆ reserved A) :
      (remainder A k t X).card ≤ links C X I := by
    refine (occupy _ I (fun _ h => wet (inner_forward f hX _ h))).trans (sum_le_sum fun _ _ => ?_)
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  have h : 4*(remainder A k t (directSet A)).card+(remainder A k t (reserved A)).card ≤
      cost A I := Nat.add_le_add (Nat.mul_le_mul_left _ (inc _ subset_union_left)) (inc _ (Subset.refl _))
  apply h.trans
  have hu : (peaks C I).biUnion (block A k t) = I := partition C I
  have hh := sum_le_sum (s:=peaks C I) fun _ hy => excess f hy
  unfold cost links at *
  rw [sum_add_distrib,← mul_sum,← sum_biUnion (separate C I),← sum_biUnion (separate C I),
    sum_add_distrib,← mul_sum,← mul_sum,← card_biUnion (separate C I),sum_boole] at hh
  rw [partition C I] at hh
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3
    (card_le_card (fun _ h => (mem_filter.mp h).2))) _)

end QGCT.Quantum.Basin
