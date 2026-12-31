module

public import QGCT.Cycles.SparseRoute
public import QGCT.Cycles.Events

/-!
# The projected network preserves the exact gate-check price
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Checks

variable {V Q : Type*}
variable {R : Rules α V Q} {b : V → Bool} {q r : Q} {v : V} {c e t : Bool}
  {x : Rail V Q} {d : Option V}

variable [Fintype V] [Fintype Q] {H : Q → Prop} {f : Q → Option V} {L : List Q}

def short (R : Rules α V Q) := close (sparse R) (sparseTwist R) (start R)

def shortBase (R : Rules α V Q) := (short R).length*Fintype.card (Used R)

abbrev cylinderRanks {X : Type*} [Fintype X] [DecidableEq X] (K : Type*) [Field K]
    (D : Network α X) (π : Equiv.Perm X) (S : Set α) := ranks K (labels D π) S

variable {K : Type*} [Field K]

theorem short_iff : shortBase R ∈ cylinderRanks K (short R) (sparseTwist R) S ↔ Feasible R S := by
  have hr : shortBase R = ((sparse R).length+1)*Fintype.card (Used R) := by
    rw [shortBase,short,close_length]
  rw [hr]
  constructor
  · intro h
    let u := fun (x : Used R) (i : Wire V Q) => seed (K:=K) x.val i
    have he : pad (retained R) u=seed := by
      funext x i
      by_cases hx : retained R x
      · simp [pad,hx,u]
      have hn : x≠entry i := fun e => hx (e.symm ▸ (start R i).property)
      simp [pad,hx,seed,hn]
    obtain ⟨w,hw,ht⟩ := close_transfer (D:=sparse R) (a:=start R) (π:=sparseTwist R) h u
    rw [sparse] at hw
    have hw' := hw.pad
    rw [he] at hw'
    apply feasible_of_pure hw' order_nodup order_complete
    apply pure_of_rescale
    intro i
    obtain ⟨c,hc⟩ := ht i
    rw [sparseTwist_start] at hc
    refine ⟨c,fun j => ?_⟩
    change u (start R i) j=c*pad (retained R) w (stop R i).val j
    rw [pad_val,hc]
  rintro ⟨b,hb,hp⟩
  obtain ⟨v,hv,he⟩ := sparse_route (H:=fun _ => True) hb (fun q _ => hp q)
  exact hv.exact_close (a:=start R) (π:=sparseTwist R) (fun i => by
    rw [sparseTwist_start]
    exact he i (by cases i <;> trivial)) K

theorem short_minimum (R : Rules α V Q) (S : Set α) (q : Q) {b : V → Bool}
    (hb : Allowed R S b) (hp : ∀ r, r≠q → Pass R b r) (K : Type*) [Field K] :
    IsLeast (cylinderRanks K (short R) (sparseTwist R) S) (shortBase R + if Feasible R S then 0 else 1) := by
  split
  · rename_i h
    rw [add_zero]
    exact ⟨short_iff.mpr h,fun _ hr => compulsory hr⟩
  rename_i h
  have hl (r) (hr : r∈cylinderRanks K (short R) (sparseTwist R) S) : shortBase R+1≤r :=
    lt_of_le_of_ne (show shortBase R≤r from compulsory hr)
      (fun e => h (short_iff.mp (e.symm ▸ hr)))
  obtain ⟨v,hv,he⟩ := sparse_route (H:=fun r => r≠q) hb hp
  have hu : ∃ r∈cylinderRanks K (short R) (sparseTwist R) S, r≤shortBase R+1 := by
    rw [shortBase,short,close_length]
    apply hv.almost_close (a:=start R) (π:=sparseTwist R) (.inr q)
    intro i hi
    rw [sparseTwist_start]
    apply he
    cases i with
    | inl => trivial
    | inr r => exact fun h => hi (congrArg Sum.inr h)
  obtain ⟨r,hr,h'⟩ := hu
  exact ⟨(le_antisymm h' (hl r hr)) ▸ hr,hl⟩

universe u

/-- The same compressed pool and baseline work for all field choices of
a fixed universe. Only the single-omission witness may depend on S. -/
theorem compact_price (R : Rules α V Q) :
    ∃ P : BinaryPool α (Fin (Fintype.card (Used R) + Contract.expense (short R)))
        (Row (short R)), ∀ (K : Type u) [Field K] (S : Set α) (q : Q) (b : V → Bool),
      Allowed R S b → (∀ r, r≠q → Pass R b r) →
      IsLeast (ranks K P S) (Contract.expense (short R) + if Feasible R S then 0 else 1) := by
  obtain ⟨P,hp⟩ := Contract.compress.{u} (short R) (sparseTwist R)
  exact ⟨P,fun K _ S q b hb h => hp K S _ (short_minimum R S q hb h K)⟩

end Checks

end Switching

end QGCT.Cycles
