module

public import QGCT.Gap.GuardMaskPerturb

/-!
# Two-sided price bounds for any nonconstant reference

Relative to the old table lifted to the larger arity,
every essential payload coordinate costs at least one
gate in the ordinary, batch and limiting price models.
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



theorem base_free (n r : ℕ) : Free (front (n:=n) (m:=r)) :=
  fun i => ⟨i.castAdd r,fun _ => rfl⟩

theorem rear_free (n r : ℕ) : Free (rear (n:=n) (m:=r)) :=
  fun i => ⟨Fin.natAdd n i,fun _ => rfl⟩

theorem undo {a : BitString r} (ha : g a = true) (h : Wire n) :
    changeTable h g ∘ Xor.select n a = h := by
  funext x
  simp [changeTable,Xor.select,ha]

theorem change_support {i : Fin r} (hi : Support.Uses g i) (h : Wire n) :
    Support.Uses (changeTable h g) (Fin.natAdd n i) := by
  obtain ⟨x,hx⟩ := hi
  refine ⟨Fin.append (ground n) x,?_⟩
  rw [appended]
  simpa [changeTable] using hx

theorem prices_below (hh : ¬Static h) {a : BitString r} (ha : g a = true) (N : ℕ) :
    batchCost {baseTable h r} N + N*(Support.support g).card ≤ batchCost {changeTable h g} N ∧
    maximumPrice {baseTable h r} + (Support.support g).card ≤ maximumPrice {changeTable h g} := by
  have hl : Cut.Live (Xor.select n a) (changeTable h g) := by
    rintro ⟨b,hb⟩
    rw [undo ha] at hb
    exact hh ⟨b,hb⟩
  have hm : (Support.support g).card ≤
      (Cut.paid (Xor.select n a) {changeTable h g}).card := by
    rw [← card_image_of_injective _ (Fin.natAdd_injective r n)]
    apply card_le_card
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact Cut.charge (select_pinned _ _ _) (Set.mem_singleton _)
      (change_support (Support.mem_support.mp hi) _) hl
  have hb := Cut.singleton_batch (select_simple n a) hl N
  have hp := Cut.price (select_simple n a) ({changeTable h g} : Pool _)
  rw [undo ha] at hb
  rw [Cut.project_singleton hl,undo ha] at hp
  exact ⟨(Nat.add_le_add ((base_free n r).batch h N) (Nat.mul_le_mul_left N hm)).trans hb,
    (add_le_add ((base_free n r).price h) (by exact_mod_cast hm)).trans hp⟩

theorem prices_above (h : Wire n) (g : Wire r) (N : ℕ) :
    batchCost {changeTable h g} N ≤ batchCost {baseTable h r} N + batchCost {g} N + N*4 ∧
    maximumPrice {changeTable h g} ≤ maximumPrice {baseTable h r} + maximumPrice {g} + 4 := by
  have he : changeTable h g = fun s => baseTable h r s ^^ (true ^^ (g ∘ rear) s) := by
    funext x
    simp [baseTable,changeTable]
  rw [he]
  exact ⟨(merge_batch _ _ _ _).trans (Nat.add_le_add_right
    (Nat.add_le_add_left ((rear_free n r).batch g N) _) _),
    (merge_price _ _ _).trans (add_le_add_left (add_le_add_right ((rear_free n r).price g) _) _)⟩

theorem table_cost (hh : ¬Static h) (hg : ∃ x, g x = false) (m : ℕ) :
    poolCost {Bool.not ∘ h} + (Support.support g).card + 11*m ≤
      poolCost {changeTable h (chain g m)} := by
  let X := fun x => Fin.append (control n r m x) (payload n r m x)
  have hx : Free X := by
    intro i
    cases i using Fin.addCases with
    | left i =>
      obtain ⟨j,hj⟩ := control_free n r m i
      exact ⟨j,fun s => by simp [X,hj]⟩
    | right i =>
      obtain ⟨j,hj⟩ := payload_free n r m i
      exact ⟨j,fun s => by simp [X,hj]⟩
  have he : changeTable h (chain g m) ∘ X = combine (Bool.not ∘ h) g m := by
    funext s
    simp [changeTable,X,combine]
  have hl := lower (Toggle.not_live hh) hg m
  rw [← he] at hl
  exact hl.trans (hx.cost _)

theorem complement_cost (h : Wire n) (r : ℕ) :
    poolCost {baseTable h r} ≤ poolCost {Bool.not ∘ h} + 1 := by
  have hh := negation (Bool.not ∘ h)
  rw [show Bool.not ∘ Bool.not ∘ h = h by funext x; simp] at hh
  exact ((base_free n r).cost h).trans hh

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
