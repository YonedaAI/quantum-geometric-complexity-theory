module

public import QGCT.Gap.ZoneOneSlot
public import QGCT.Gap.PointedPrice
public import QGCT.Voting.Sources

/-!
# Exact optimality of the buffered star construction

The central input is hidden for the orientation test. Each leaf
is visibly sensitive and each arm is a distinct marked output.
This yields a sharp integral price and exact unrestricted costs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone.Star

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

open Balance (paid mem_paid paid_inputs)

variable {i j : Fin d}

open Pointed

theorem leaves (i : Fin d) : Hits {0} (all d) true (arm i) i.succ := by
  refine ⟨by simp,rfl,?_⟩
  simp [arm,Pointed.flip,all]

theorem center (i : Fin d) : Hidden {0} (arm i) := by
  refine ⟨0,rfl,all d,?_⟩
  simp [arm,all,Fin.succ_ne_zero]

theorem relevant (d : ℕ) : Family {0} (all d) true (family d : Pool (d+1))
    (univ.image Fin.succ) where
  distinct f hf := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact ⟨by simp,center i,i.succ,leaves i⟩
  witnesses j hj := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact ⟨arm i,mem_image_of_mem arm (mem_univ i),leaves i⟩

theorem value (d : ℕ) : (univ.image (Fin.succ : Fin d → Fin (d+1))).card +
    Nat.card (family d : Pool (d+1)) = 2*d := by
  rw [Nat.card_coe_set_eq,Set.ncard_coe_finset,size,card_image_of_injective _
    (fun i j h => Fin.succ_injective _ h),card_univ,Fintype.card_fin,two_mul]

theorem circuit_upper (d : ℕ) : poolCost (family d : Pool (d+1)) ≤ 2*d := by
  have hs (i : Fin d) : complexity interpretation (Cslib.Circuits.single (arm i)) ≤ 2 := by
    let u : BooleanFunction (d+1) := fun x => x 0 && x i.succ
    let v : Fin (signature.Arity Op.and) → BooleanFunction (d+1) :=
      fun j x => if j.val = 0 then x 0 else x i.succ
    have hv (j) : v j ∈ inputs (d+1) := by
      by_cases he : j.val = 0
      · exact ⟨0,funext fun x => by simp only [v,he,ite_true]⟩
      exact ⟨i.succ,funext fun x => by simp only [v,he,ite_false]⟩
    let P := optimalPrice (d+1)
    have h₁ : P.value (insert u (inputs (d+1))) ≤ 1 := by
      simpa only [P,(optimalPrice (d+1)).free,zero_add] using!
        P.step (inputs _) .and v hv
    have h₂ := P.step (insert u (inputs _)) .not (fun _ => u) (fun _ => Set.mem_insert _ _)
    rw [← optimalPrice_singleton]
    exact (P.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).trans
      (h₂.trans (Nat.add_le_add_right h₁ _))
  unfold family
  apply (Voting.image_cost _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm d 2] using
    sum_le_sum (s:=univ) (fun i _ => hs i)

theorem exact_price (d : ℕ) : maximumPrice (family d : Pool (d+1)) = 2*d := by
  have he := (relevant d).maximum
  rw [value] at he
  push_cast at he
  exact le_antisymm ((Voting.maximum_cost _).trans (by exact_mod_cast circuit_upper d)) he

theorem exact_circuit (d : ℕ) : poolCost (family d : Pool (d+1)) = 2*d :=
  le_antisymm (circuit_upper d) ((value d).ge.trans (relevant d).circuit)

theorem exact_batch (d N : ℕ) : batchCost (family d : Pool (d+1)) N = N*(2*d) := by
  have hh := (relevant d).batch N
  rw [value] at hh
  exact le_antisymm ((batchCost_upper _ _).trans
    (Nat.mul_le_mul_left N (circuit_upper d))) hh

theorem reserve_lower {Z : Multiset (Pool (d+1))}
    (hr : Run (rules (d+1)) (Z + N • {∅}) (Z + N • {(family d : Pool (d+1))}) c) :
    N*(2*d) ≤ c := by
  simpa only [value] using (relevant d).reserve hr

end QGCT.Gap.Library.Zone.Star
