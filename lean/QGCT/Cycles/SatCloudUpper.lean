module

public import QGCT.Cycles.SatCloudSubcube

/-!
# A converse to the raw suffix packing theorem

Only preservation of the positive length-m inputs is needed. Even
disjointness can be tested on just one fixed tautological suffix.
The bound applies to all raw prefixes, including unfinished frames.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

structure Packing (P : I → Word) (n m : ℕ) : Prop where
  lengths : ∀ i, (P i).length + m = n
  preserve : ∀ i, Preserve (P i) m
  separate : ∀ i j w, Relay.row n (P i ++ probe m) w = true →
    Relay.row n (P j ++ probe m) w = true → i = j

theorem Family.packing (F : Family I n m) (hm : 23 ≤ m) :
    Packing (fun i => F.pre i m) n m := by
  refine ⟨fun i => F.lengths i m le_rfl,?_,?_⟩
  · intro i x hx hp
    simpa only [hx] using (F.correct i x hx.le).mpr hp
  intro i j w h₁ h₂
  apply F.disjoint i j (probe m) (probe m) w (probe_length hm).le (probe_length hm).le
  · rwa [probe_length hm]
  rwa [probe_length hm]

variable {P : I → Word}

theorem Packing.positive (h : Packing P n m) (hm : 23 ≤ m) :
    Separated (fun i => P i ++ probe m) n :=
  ⟨fun i => by rw [List.length_append,probe_length hm,h.lengths],
    fun i => h.preserve i _ (probe_length hm) (probe_good m),h.separate⟩

variable [Fintype I]

theorem Packing.card_le (h : Packing P n m) (hm : 23 ≤ m)
    (ht : ∀ i, clauses (P i) m ≤ t) : Fintype.card I ≤ 2^t := by
  let Y := fun i => P i ++ probe m
  have hs : Separated Y n := h.positive hm
  have hu (i : I) : 2^n ≤ Fintype.card (Accepted (Y i) n)*2^t := by
    obtain ⟨w,hw⟩ := (row_iff (hs.lengths i)).mp (hs.positive i)
    exact ((h.preserve i).certificate (hs.lengths i) w hw).budget.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (ht i)))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^n)
  calc
    _ = ∑ _i : I, (2:ℕ)^n := by simp
    _ ≤ ∑ i, Fintype.card (Accepted (Y i) n) * 2^t := sum_le_sum (fun i _ => hu i)
    _ ≤ _ := by
      rw [← sum_mul,mul_comm (2^t)]
      exact Nat.mul_le_mul_right _ hs.witness_card

theorem Packing.upper (h : Packing P n m) {a : ℕ} (hm : overhead a < m) :
    Fintype.card I ≤ 2^((scale a+11)*(n-m+11)/(scale a*(m-overhead a))) := by
  have he : 23 ≤ m := by unfold overhead at hm;omega
  refine h.card_le he fun i => (Nat.le_div_iff_mul_le ?_).mpr ?_
  · have hm' := Nat.sub_pos_of_lt hm
    unfold scale
    positivity
  have hl := h.lengths i
  rw [show n-m = (P i).length by omega]
  exact core_bound _ _ _

theorem Packing.relative (h : Packing P n m) {c : ℕ} (hc : 0 < c)
    (hm : 2*(c+1)*overhead (3*c) ≤ m) :
    Fintype.card I ≤ 2^((c+1)*(n-m+11)/(c*m)) := by
  have he : 23 ≤ m := by
    have := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*(c+1))).trans hm
    have hh : 0 < 2^(3*c) := by positivity
    unfold overhead at this
    omega
  refine h.card_le he fun i => (Nat.le_div_iff_mul_le (by positivity : 0 < c*m)).mpr ?_
  have hl := h.lengths i
  rw [show n-m = (P i).length by omega]
  exact core_relative _ hm

theorem Packing.lower_length (h : Packing P n m) {c : ℕ} (hc : 0 < c)
    (hm : 2*(c+1)*overhead (3*c) ≤ m) (hr : 2^r ≤ Fintype.card I) :
    r*(c*m) ≤ (c+1)*(n-m+11) := by
  have ht := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hr.trans (h.relative hc hm))
  exact (Nat.mul_le_mul_right _ ht).trans (Nat.div_mul_le_self ..)

end Suffix

end CloudGeometry

end QGCT.Cycles
