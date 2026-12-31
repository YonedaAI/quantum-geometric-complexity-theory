module

public import QGCT.Gap.GuardMaskAddress

/-!
# A matching lower bound for the batch and price increments

Pin all old coordinates to an accepting row and leave
the fresh bits alone. Every essential old coordinate is
charged by the ordered coverage restriction.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Scatter

open BooleanSemantics Slices
open Slices.Lift (front rear)

variable {h : Wire n} {u : Wire (n+r)} {d N : ℕ}



def freeze (a : BitString n) : (r : ℕ) → BitString (n+r) → BitString (n+r)
  | 0,_ => a
  | r+1,x => Fin.cons (x 0) (freeze a r (Fin.tail x))

def offset {n : ℕ} (i : Fin n) : (r : ℕ) → Fin (n+r)
  | 0 => i
  | r+1 => (offset i r).succ

theorem offset_injective (n r : ℕ) : Function.Injective (fun i : Fin n => offset i r) := by
  induction r with
  | zero => exact Function.injective_id
  | succ r ih =>
    intro i j h
    exact ih (Fin.succ_injective _ h)

theorem freeze_simple (a : BitString n) (r : ℕ) : Cut.Simple (freeze a r) := by
  induction r with
  | zero => exact fun i hi => (hi ⟨a i,rfl⟩).elim
  | succ r ih =>
    intro i hi
    cases i using Fin.cases with
    | zero => exact ⟨0,by simp [freeze]⟩
    | succ i =>
      have h : Cut.Live (freeze a r) (source i) := by
        rintro ⟨b,hb⟩
        apply hi
        refine ⟨b,funext fun s => ?_⟩
        simpa [source,freeze] using congrFun hb (Fin.tail s)
      obtain ⟨j,hj⟩ := ih i h
      exact ⟨j.succ,fun s => by simp [freeze,hj]; rfl⟩

theorem freeze_offset (a : BitString n) (i : Fin n) (r : ℕ) (x : BitString (n+r)) :
    freeze a r x (offset i r) = a i := by
  induction r with
  | zero => rfl
  | succ r ih => simp [offset,freeze,ih]

theorem freeze_mask (h : Wire n) (a : BitString n) (r : ℕ) :
    maskParity h r ∘ freeze a r = maskParity (fun _ : BitString n => h a) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext x
    simp only [Function.comp_apply,maskParity_step,balancedLift,freeze,Fin.cons_zero,Fin.tail_cons]
    exact congrArg (fun b => x 0 ^^ b) (congrFun ih (Fin.tail x))

theorem mask_uses {i : Fin n} (hi : Support.Uses h i) (r : ℕ) :
    Support.Uses (maskParity h r) (offset i r) := by
  induction r with
  | zero => exact hi
  | succ r ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨Fin.cons false x,?_⟩
    simpa [maskParity_step,balancedLift,offset,← Fin.cons_update] using hx

theorem freeze_live (h : Wire n) (a : BitString n) (d : ℕ) :
    Cut.Live (freeze a (d+1)) (maskParity h (d+1)) := by
  rintro ⟨b,he⟩
  rw [freeze_mask,maskParity_step] at he
  exact Xor.live _ ⟨b,he⟩

theorem freeze_count (h : Wire n) (a : BitString n) (d : ℕ) :
    (Support.support h).card ≤ (Cut.paid (freeze a (d+1)) {maskParity h (d+1)}).card := by
  rw [← card_image_of_injective _ (offset_injective n (d+1))]
  apply card_le_card
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  apply Cut.charge _ (Set.mem_singleton _) (mask_uses (Support.mem_support.mp hi) _) (freeze_live _ _ _)
  exact fun hn => hn ⟨a i,funext (freeze_offset a i _)⟩

theorem freeze_batch {a : BitString n} (ha : h a = true) (d N : ℕ) :
    batchCost {maskParity (fun _ : BitString n => true) (d+1)} N + N*(Support.support h).card ≤
      batchCost {maskParity h (d+1)} N := by
  have hh := Cut.singleton_batch (freeze_simple a (d+1)) (freeze_live h a d) N
  rw [freeze_mask,ha] at hh
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (freeze_count h a d)) _).trans hh

theorem freeze_price {a : BitString n} (ha : h a = true) (d : ℕ) :
    maximumPrice {maskParity (fun _ : BitString n => true) (d+1)} + (Support.support h).card ≤
      maximumPrice {maskParity h (d+1)} := by
  have hh := Cut.price (freeze_simple a (d+1)) ({maskParity h (d+1)} : Pool _)
  rw [Cut.project_singleton (freeze_live h a d),freeze_mask,ha] at hh
  exact (add_le_add_right (by exact_mod_cast freeze_count h a d) _).trans hh

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
