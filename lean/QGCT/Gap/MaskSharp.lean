module

public import QGCT.Gap.MaskRandomized

/-!
# Sharpness of the one-bit masked cost interval

A paid final complement can be absorbed into the four gates
of a fresh XOR by using the dual four-gate circuit.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Xor

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open BooleanSemantics

variable {f : Wire n} {U : Pool n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

theorem absorb (f : Wire n) :
    poolCost {balancedLift (Bool.not ∘ f)} ≤ poolCost {f} + 4 := by
  obtain ⟨p,hp⟩ := poolCost_spec ({f} : Pool n)
  obtain ⟨q,hq,_⟩ := project p
  let u := firstBit n
  let v := f ∘ (Fin.tail (α:=fun _ : Fin (n+1) => Bool))
  let args (a b : Wire (n+1)) (i : Fin 2) := if i.val = 0 then a else b
  have ha (i) : args u v i ∈ available interpretation q := by
    unfold args
    split
    · exact ⟨.input 0,rfl⟩
    exact hq _ (hp (Set.mem_singleton _))
  obtain ⟨r,hr,h₁,_⟩ := Slices.Full.append q .or (args u v) ha
  obtain ⟨s,hs,h₂,_⟩ := Slices.Full.append r .and (args u v) (fun i => hr (ha i))
  obtain ⟨t,ht,h₃,_⟩ := Slices.Full.append s .not (fun _ => _) (fun _ => hs h₁)
  obtain ⟨w,_,h₄,_⟩ := Slices.Full.append t .or (args _ _) (fun i => by
    unfold args
    split
    · exact ht h₂
    exact h₃)
  have he : balancedLift (Bool.not ∘ f) = (fun x => (u x && v x) || !(u x || v x)) := by
    funext x
    change (u x ^^ !(v x)) = _
    cases u x <;> cases v x <;> rfl
  rw [he]
  exact poolCost_le w (Set.singleton_subset_iff.mpr h₄)

theorem cheaper_sign (hf : ¬ Static f) (he : poolCost {Bool.not ∘ f}+1 = poolCost {f}) :
    poolCost {balancedLift f} = poolCost {f} + 3 := by
  refine le_antisymm ?_ ?_
  · have h := absorb (Bool.not ∘ f)
    rw [show Bool.not ∘ (Bool.not ∘ f) = f by funext x; simp] at h
    omega
  exact (ordinary hf 1).1

theorem source_cost (i : Fin n) : poolCost {source i} = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact poolCost_le (.empty) (Set.singleton_subset_iff.mpr ⟨.input i,rfl⟩)

theorem neg_source_cost (i : Fin n) : poolCost {Bool.not ∘ source i} = 1 := by
  apply le_antisymm
  · obtain ⟨q,_,hq,_⟩ := Slices.Full.append (.empty (inputCount:=n)) .not
      (fun _ => source i) (fun _ => ⟨.input i,rfl⟩)
    exact poolCost_le q (Set.singleton_subset_iff.mpr hq)
  obtain ⟨p,hp⟩ := poolCost_spec ({Bool.not ∘ source i} : Pool n)
  by_contra! h
  have he : poolCost {Bool.not ∘ source i} = 0 := by omega
  obtain ⟨w,hw⟩ := hp (Set.mem_singleton _)
  cases w with
  | gate j => have := j.isLt; omega
  | input j => exact Bool.noConfusion (congrFun hw (ground n))


theorem sharp_lower (i : Fin n) :
    poolCost {balancedLift (Bool.not ∘ source i)} = poolCost {Bool.not ∘ source i} + 3 := by
  apply cheaper_sign
  · rintro ⟨c,hc⟩
    apply primary_varies i
    refine ⟨!c,funext fun x => ?_⟩
    simpa using congrArg Bool.not (congrFun hc x)
  rw [show Bool.not ∘ (Bool.not ∘ source i) = source i by funext x; simp,
    source_cost,neg_source_cost]

theorem sharp_upper :
    poolCost {balancedLift (source (0 : Fin 1))} = poolCost {source (0 : Fin 1)} + 4 := by
  have h : balancedLift (source (0 : Fin 1)) = parity 2 := by decide
  rw [h,source_cost,Slices.Lift.cost_single,Slices.Full.parity_exact (by decide)]

end QGCT.Gap.PairTests.Isolation.Xor
