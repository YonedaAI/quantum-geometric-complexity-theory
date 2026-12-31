module

public import QGCT.Gap.TupleSparseColor

/-!
# One family separates all zero entries

Choose R independent colorings. A fixed zero entry escapes
detection in at most a 2⁻ᴿ fraction of these families. The
union bound over the k times 2ⁿ possible entries leaves a
single deterministic family that detects every zero.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Sparse

variable {v : Fin k → BooleanFunction n} {q R t : ℕ}
  {i j : Fin k} {x : BitString n}


abbrev Family (k q R : ℕ) := Fin R → Color k q

def misses (v : Fin k → BooleanFunction n) (q R : ℕ) (p : Fin k × BitString n) :=
  univ.filter fun F : Family k q R => v p.1 p.2 = false ∧ ∀ r, F r ∈ bad v q p.1 p.2

def failure (v : Fin k → BooleanFunction n) (q R : ℕ) :=
  univ.biUnion (misses v q R)

def Separates (v : Fin k → BooleanFunction n) (F : Family k q R) :=
  ∀ i x, v i x = true ↔ ∀ r, ∃ j, v j x = true ∧ F r i = F r j

theorem repeated (hv : Weight v t) (hq : 2*t ≤ q) (hp : 0 < q) (R : ℕ)
    (p : Fin k × BitString n) :
    2^R * (misses v q R p).card ≤ Fintype.card (Family k q R) := by
  by_cases hi : v p.1 p.2 = false
  · let a : ↥(misses v q R p) → Fin R → ↥(bad v q p.1 p.2) :=
      fun F r => ⟨F.val r,(mem_filter.mp F.property).2.2 r⟩
    have ha : Function.Injective a := by
      intro F G he
      exact Subtype.ext (funext fun r => congrArg Subtype.val (congrFun he r))
    have hu : (misses v q R p).card ≤ (bad v q p.1 p.2).card ^ R := by
      simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
        Fintype.card_le_of_injective a ha
    apply (Nat.mul_le_mul_left _ hu).trans
    rw [← mul_pow,show Fintype.card (Family k q R) = Fintype.card (Color k q) ^ R by
      unfold Family
      rw [Fintype.card_fun,Fintype.card_fin]]
    exact Nat.pow_le_pow_left (half hv hq hp hi) _
  have he : misses v q R p = ∅ := by simp [misses,hi]
  simp [he]

theorem union_bound (hv : Weight v t) (hq : 2*t ≤ q) (hp : 0 < q) (R : ℕ) :
    2^R * (failure v q R).card ≤ k*2^n * Fintype.card (Family k q R) := by
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  have hh := sum_le_sum (s:=univ) (fun p _ => repeated hv hq hp R p)
  simpa [BitString] using hh

theorem separates {F : Family k q R} (h : F ∉ failure v q R) : Separates v F := by
  intro i x
  constructor
  · exact fun hi r => ⟨i,hi,rfl⟩
  intro hh
  by_contra hn
  exact h (mem_biUnion.mpr ⟨(i,x),mem_univ _,mem_filter.mpr
    ⟨mem_univ _,Bool.not_eq_true _ |>.mp hn,fun r => collision.mpr (hh r)⟩⟩)

theorem exists_family (hv : Weight v t) (hq : 2*t ≤ q) (hp : 0 < q) (hR : k*2^n < 2^R) :
    ∃ F : Family k q R, Separates v F := by
  let _ : Nonempty (Family k q R) := ⟨fun _ _ => ⟨0,hp⟩⟩
  have h := (union_bound hv hq hp R).trans_lt (Nat.mul_lt_mul_of_pos_right hR Fintype.card_pos)
  have hl : (failure v q R).card < (univ : Finset (Family k q R)).card := by
    rw [card_univ]
    exact lt_of_mul_lt_mul_left' h
  obtain ⟨F,_,hF⟩ := exists_mem_notMem_of_card_lt_card hl
  exact ⟨F,separates hF⟩

def rounds (n k : ℕ) := Nat.log 2 k + 1 + n

theorem short (hv : Weight v t) (ht : 0 < t) :
    ∃ F : Family k (2*t) (rounds n k), Separates v F := by
  apply exists_family hv le_rfl (by omega)
  rw [rounds,pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k) (by positivity)

end Sparse

end QGCT.Gap.Tuple