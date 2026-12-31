module

public import QGCT.Gap.TupleTransfer

/-!
# Turning a family of simultaneous tables into scalar tables

The concatenation of a data string and an address selects the
entry at precisely that row and column. It gives an injection at
the level of truth tables, independent of the circuit presentations.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


variable {c s D : ℕ}

def flatten (v : Table n d) : BooleanFunction (n+d) :=
  readout (Fin.natAdd n) (Fin.castAdd d) v

theorem presents (v : Table n d) : Presents v (flatten v) :=
  ⟨rfl,Fin.natAdd n,Fin.castAdd d,rfl⟩

@[simp] theorem flatten_apply (v : Table n d) (x : BitString n) (a : BitString d) :
    flatten v (Fin.append x a) = v a x := by
  have hl : Fin.append x a ∘ Fin.castAdd d = x := funext (Fin.append_left x a)
  have hr : Fin.append x a ∘ Fin.natAdd n = a := funext (Fin.append_right x a)
  simp only [flatten,readout,hl,hr]

theorem injective : Function.Injective (flatten (n:=n) (d:=d)) := by
  intro v w h
  funext a x
  simpa only [flatten_apply] using congrFun h (Fin.append x a)

def unusual (c n d : ℕ) : Set (Table n d) := {v | ¬ Typical c (flatten v)}

theorem unusual_le (c n d : ℕ) : (unusual c n d).ncard ≤ (exceptional c (n+d)).ncard := by
  rw [← Set.ncard_image_of_injective _ injective]
  apply Set.ncard_mono
  rintro _ ⟨v,hv,rfl⟩
  exact hv

theorem popular (T : Set (Table n d)) (hc : (exceptional c (n+d)).ncard < T.ncard) :
    ∃ v ∈ T, Typical c (flatten v) := by
  obtain ⟨v,hv,h⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard ((unusual_le c n d).trans_lt hc)
  exact ⟨v,hv,by_contra h⟩

theorem finite_transfer (T : Set (Table n d)) (hm : n+d+1 ≤ s) (hs : s ≤ 2^D)
    (hc : 2^((D+8)*s) < T.ncard) :
    ∃ v ∈ T, s < gates (flatten v) ∧
      maximumPrice {flatten v} ≤ maximumPrice (Set.range v) + fee d ∧
      ∀ N, batchCost {flatten v} N ≤ batchCost (Set.range v) N + N*fee d := by
  have hh := (count hm hs).trans_lt hc
  rw [← Set.ncard_image_of_injective _ injective] at hh
  obtain ⟨_,⟨v,hv,rfl⟩,h⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hh
  exact ⟨v,hv,lt_of_not_ge (fun he => h (small_iff.mpr he)),(presents v).price,(presents v).batch⟩

theorem families (hc : 0 < c) :
    ∃ m₀, ∀ n d, m₀ ≤ n+d → ∀ L : ℕ, 8 ≤ L → 2^L ≤ n+d →
      ∀ T : Set (Table n d), 2^(2^(n+d) - (L-8)*(2^(n+d)/(n+d))) < T.ncard →
      ∃ v ∈ T, Typical c (flatten v) := by
  obtain ⟨m₀,h⟩ := Filter.eventually_atTop.mp (exception_count hc)
  exact ⟨m₀,fun n d hm L hL hp T hT => popular T ((h _ hm _ hL hp).trans_lt hT)⟩

end QGCT.Gap.Tuple
