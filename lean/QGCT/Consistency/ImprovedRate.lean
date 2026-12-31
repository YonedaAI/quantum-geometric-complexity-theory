module

public import QGCT.Consistency.AllPairs

/-!
# A gain of one gate per thirty-seven raw input positions

The complete SAT table has this bound at every length, allowing
arbitrarily many gates shared between levels and unrestricted
fan-out. The sharper prefix inequality also charges multiple
visible bits followed by a completely uncharged decoder.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.LocalBits

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


variable {G : Word → BitString k} {tag : BitString r} {t : ℕ}

def charge (m k : ℕ) := (75*(m-35-k)+36)/37

theorem fixed_tag (h : Signals.Separates G tag n) :
    charge (n-extent r) k ≤ Signals.cost G n := by
  have := ratio h
  unfold charge
  omega

theorem single (h : Decodes f n e (Locks.code tag)) :
    charge (n-extent r) 1 ≤ Centered.excess (Master.language f) n := by
  rw [←Signals.bit_cost]
  apply fixed_tag (tag := tag)
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ hx hy he
  rw [←h x hx,←h y hy,show f _ = f _ from congrFun he 0]

theorem sat_charge (n : ℕ) : charge n 1 ≤ Centered.excess Prefix.sat.language n := by
  let f (w : Word) := decide (w ∈ Prefix.sat.language)
  have he : Master.language f = Prefix.sat.language := Set.ext fun x => by
    change f x = true ↔ x ∈ Prefix.sat.language
    simp [f]
  let tag : BitString 0 := fun _ => false
  have h : Decodes f n false (Locks.code tag) := by
    intro x _
    simp [f]
  simpa [extent,he] using single h

theorem sat_gates (n : ℕ) :
    2*n+n/37-72 ≤ complexity interpretation (Circuits.single (Prefix.sat.language.slice n)) := by
  rw [←Centered.excess_eq]
  apply le_trans _ (sat_charge n)
  unfold charge
  omega

theorem exceptions {α : Type*} [Fintype α] {L : Word → α} {q' : α → ℕ}
    (h : Signals.Supports L n q') (r : ℕ) :
    (Signals.exceptions L n r).card ≤ Signals.energy L n q' := by
  have he : Signals.exceptions L n r ⊆
      (Signals.liable L n).biUnion (Signals.lit L n r) := by
    intro u hu
    obtain ⟨a,ha,hh⟩ := mem_biUnion.mp hu
    obtain ⟨x,hx,hp,hf⟩ := (mem_filter.mp hh).2
    have hh' : a ∈ Signals.positive L n := mem_filter.mpr ⟨mem_univ _,_,hx,hp,hf⟩
    exact mem_biUnion.mpr ⟨a,mem_inter.mpr ⟨ha,hh'⟩,hh⟩
  exact (card_le_card he).trans (card_biUnion_le.trans (sum_le_sum fun _ ha =>
    h.capacity (mem_filter.mp (mem_inter.mp ha).1).2 r))

theorem gate_or_queries {q' : BitString k → ℕ} (h : Signals.Supports G n q') (r : ℕ) :
    charge (n-extent r) k ≤ Signals.cost G n ∨ 2^r ≤ Signals.energy G n q' := by
  by_cases he : ∃ u : BitString r, u ∉ Signals.exceptions G n r
  · obtain ⟨u,hu⟩ := he
    exact Or.inl (fixed_tag (Signals.separates hu))
  have ht : univ ⊆ Signals.exceptions G n r := fun u _ => of_not_not fun hu => he ⟨u,hu⟩
  have := (card_le_card ht).trans (exceptions h r)
  rw [card_univ,BitString.card] at this
  exact Or.inr this

theorem assisted (h : Signals.Supports G n (fun _ => t)) :
    charge (n-extent (k+(2*t.size+6))) k ≤ Signals.cost G n := by
  apply (gate_or_queries h _).resolve_right
  apply not_le_of_gt
  rw [Signals.energy_const]
  apply (Nat.mul_le_mul_right _ (card_le_univ _)).trans_lt
  rw [BitString.card,pow_add,show 2*t.size+6 = pins t-1 by unfold pins; omega]
  exact Nat.mul_lt_mul_of_pos_left (beyond t) (Nat.two_pow_pos _)

end QGCT.Consistency.LocalBits
