module

public import QGCT.Cycles.SatExtension

/-!
# One fixed uniform verifier with a prescribed finite rank gain

The initial prefix can coincide entirely with the reference. A finite
piece of a rising selector then forces one new cutoff per length. At all
later lengths use the fixed-degree diagonal on the designated markers.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Degree

open Cslib.Complexity.UniformDiagonalization
open _root_.Turing Turing.MultiTapeTM.Universal

variable {d m : ℕ} {A B D : Description}

def splice (v w : ℕ → Bool) (k n : ℕ) : Bool :=
  if n ≤ k then v n else w n

theorem splice_time (v w : ℕ → Bool) (k : ℕ) (hw : uniformChoice w) :
    uniformChoice (splice v w k) := by
  let E : Set ℕ := {n | n ≤ k ∧ v n = true}
  have he : E.Finite := (Set.finite_Iic k).subset fun n hn => hn.1
  obtain ⟨f,hf,h⟩ := he.mem_P (enc := encUnary)
  have heq : (fun x : List Bool => splice v w k x.length) =
      (fun x => if decide (x.length ≤ k) then f x.length else w x.length) := by
    funext x
    by_cases hx : x.length ≤ k
    · have hh : x.length ≤ k ∧ v x.length = true ↔ f x.length = true := h _
      simp only [hx,true_and] at hh
      simp [splice,hx,Bool.eq_iff_iff.mpr hh]
    simp [splice,hx]
  rw [uniformChoice,heq]
  exact (ComputableInPolyTime.unary_le' ComputableInPolyTime.length_bits (.const k)).ite'
    (hf.comp ComputableInPolyTime.length_bits) hw

variable (P : Mark A B)

include P in
theorem Mark.separation (hm : 4 ≤ m) : separated A B m := by
  intro n hn
  have ht : 4 < n := by omega
  have hx : P.item n ∈ A.language ↔ false = P.yes := P.response n ht false
  have hy : P.item n ∈ B.language ↔ true = P.yes := P.response n ht true
  refine ⟨P.item n,P.length _ ht,hx.trans (Iff.trans ?_ (not_congr hy).symm)⟩
  cases P.yes <;> decide

structure Fixed (D : Description) (m r d : ℕ) : Prop where
  start : 4 ≤ m
  length : D.length = Polynomial.X
  slices : ∃ v, uniformChoice v ∧ D.language = selected A B v ∧
    (∀ n, rows D n = rows (pick A B (v n)) n) ∧ (∀ n ≤ m, v n = false)
  jumps : ∀ i < r, cutoff D (m+i) < cutoff D (m+i+1)
  failure : disagrees P D d (m+r)

theorem prefix_equal {E : Description}
    (h : ∀ x : List Bool, x.length ≤ m → (x ∈ D.language ↔ x ∈ E.language)) :
    cutoff D m = cutoff E m := by
  have hf (c : ℕ) : Fits D c m ↔ Fits E c m := by
    apply exists_congr
    intro i
    exact forall_congr' fun x => forall_congr' fun hx => iff_congr Iff.rfl (h x hx)
  exact le_antisymm ((cutoff_le ..).mpr ((hf _).mpr (at_cutoff E _)))
    ((cutoff_le ..).mpr ((hf _).mp (at_cutoff D _)))

theorem fixed (ha : A.length = Polynomial.X) (hb : B.length = Polynomial.X)
    (hm : 4 ≤ m) (r d : ℕ) : ∃ D, Fixed P D m r d := by
  obtain ⟨v,hv⟩ := rising_exists ha hb (Mark.separation P hm)
  obtain ⟨E,he⟩ := hv.2 r
  let u := splice v (choice P d (m+r)) (m+r)
  have hu : uniformChoice u :=
    splice_time _ _ _ ((choice_time ..).comp ComputableInPolyTime.length_bits)
  obtain ⟨D,hl,hd,hs⟩ := selectable ha hb hu
  have hpre (n : ℕ) (hn : n ≤ m+r) : u n = v n := ite_eq_left hn
  have hcut (n : ℕ) (hn : n ≤ m+r) : cutoff D n = cutoff E n := by
    apply prefix_equal
    intro x hx
    rw [hd,he.short_answers ha hb x (hx.trans hn)]
    change x ∈ (pick A B (u x.length)).language ↔ x ∈ (pick A B (v x.length)).language
    rw [hpre _ (hx.trans hn)]
  refine ⟨D,hm,hl,⟨u,hu,hd,hs,fun n hn =>
    (hpre _ (by omega)).trans (hv.1 _ hn)⟩,?_,?_⟩
  · intro i hi
    rw [hcut _ (by omega),hcut _ (by omega)]
    exact he.jumps _ hi
  intro i
  rw [hd,← choice_item P d (show 4 ≤ m+r by omega) i]
  let x := test P (m+r) i
  have ht : m+r < x.length := by
    rw [show x = P.item (m+r+1+i) by rfl,P.length _ (by omega)]
    omega
  change x ∈ (pick A B (u x.length)).language ↔
    x ∈ (pick A B (choice P d (m+r) x.length)).language
  rw [show u x.length = choice P d (m+r) x.length from ite_eq_right ht.not_ge]

variable {P}

theorem Fixed.old_rows (h : Fixed P D m r d) (hn : n ≤ m) : rows D n = rows A n := by
  obtain ⟨v,_,_,hr,hv⟩ := h.slices
  rw [hr,hv _ hn]
  rfl

theorem Fixed.old_grid (h : Fixed P D m r d) (K : Type*) [Field K] (c : ℕ) :
    grid D c m K = grid A c m K := by
  obtain ⟨v,_,hv,_,ho⟩ := h.slices
  ext i j
  rw [QGCT.Prefix.entry,QGCT.Prefix.entry]
  have hh : cutoff D j.val = cutoff A j.val := by
    apply prefix_equal
    intro x hx
    rw [hv]
    change x ∈ (pick A B (v x.length)).language ↔ x ∈ A.language
    rw [ho _ (hx.trans (Nat.le_of_lt_succ j.isLt))]
    rfl
  rw [hh]

theorem Fixed.gain (h : Fixed P D m r d) (K : Type*) [Field K] {c : ℕ}
    (hc : cutoff D (m+r) ≤ c) :
    (grid D c (m+r) K).rank = (grid A c m K).rank + r := by
  rw [← h.old_grid K c,grid_rank,grid_rank]
  have aux (i : ℕ) (hi : i ≤ r) :
      (seen D c (m+i)).card = (seen D c m).card + i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.add_succ m i, card_seen_step
        ((cutoff_mono D (show m+i+1 ≤ m+r by omega)).trans hc) (h.jumps i hi)]
      rw [ih (by omega), Nat.add_assoc]
  exact aux r le_rfl

theorem Fixed.extension_gap (h : Fixed P D m r d) :
    (∃ L ∈ Cslib.Complexity.P encBits, restriction P D (m+r) L) ∧
    (∀ L ∈ DTIME encBits (· ^ d), ∃ b e : ℕ, ∀ u, (u-b)/2^e ≤ errors P D (m+r) L u) :=
  ⟨⟨_,lengthOnly_poly P d _,lengthOnly_exact P h.failure (h.start.trans (Nat.le_add_right ..))⟩,
    fun _ hL => density P h.failure (h.start.trans (Nat.le_add_right ..)) hL⟩

theorem Fixed.diverges (h : Fixed P D m r d) (K : Type*) [Field K] :
    QGCT.Catalog.Split.UniformCost.Diverges K D.language (· ^ d) :=
  divergence P h.failure (h.start.trans (Nat.le_add_right ..)) K

end Degree

end PrefixGeometry

end QGCT.Cycles
