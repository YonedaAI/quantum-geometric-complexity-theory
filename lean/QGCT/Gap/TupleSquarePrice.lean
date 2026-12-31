module

public import QGCT.Gap.TupleSquareSubmod

/-!
# Charging only helper insertions after adjoining all inputs
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Square

open Terminal renaming count → tally

variable {E H U V W : Pool n} {x y z : BooleanFunction n} {r a c : ℕ}
  {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}

variable {f : Code n → BooleanFunction n}


theorem free_step (hd : Disjoint E H) (hf : Certifies E H f)
    (hv : ∀ i, v i ∈ S) (hx : applyGate o v ∈ E) :
    value E H f r (insert (applyGate o v) S) ≤ value E H f r S := by
  by_cases hs : value E H f r S < r^2
  · obtain ⟨U,hu,hh,he⟩ := attain hs
    exact (upper E f (Set.insert_subset_insert hu) (admits (applyGate o v) hh)).trans
      ((waive hd hf (fun i => hu (hv i)) hx hh).trans_eq he)
  exact (cap _ _ _ _ _).trans (not_lt.mp hs)

theorem paid_step (hd : Disjoint E H) (hf : Certifies E H f)
    (hv : ∀ i, v i ∈ S) :
    value E H f r (insert (applyGate o v) S) ≤ value E H f r S + (2*r+1) := by
  by_cases hs : value E H f r S < r^2
  · obtain ⟨U,hu,hh,he⟩ := attain hs
    rw [← he]
    exact (upper E f (Set.insert_subset_insert hu) (admits (applyGate o v) hh)).trans
      (step hd hf (fun i => hu (hv i)) hh)
  exact (cap _ _ _ _ _).trans ((not_lt.mp hs).trans (Nat.le_add_right _ _))

theorem base (E H : Pool n) (f : Code n → BooleanFunction n) (r : ℕ) (S : Pool n) :
    value E H f r (inputs n) ≤ value E H f r (S ∪ inputs n) :=
  increasing _ _ _ _ Set.subset_union_right

def price (hd : Disjoint E H) (hf : Certifies E H f) (r : ℕ) : SubmodPrice n (2*r+1) where
  value S := value E H f r (S ∪ inputs n) - value E H f r (inputs n)
  mono _ _ h := Nat.sub_le_sub_right
    (increasing _ _ _ _ (Set.union_subset_union h Set.Subset.rfl)) _
  free := by rw [Set.union_self,Nat.sub_self]
  submod S T := by
    have hb := submod hd f r (S ∪ inputs n) (T ∪ inputs n)
    have he : (S ∪ inputs n) ∪ (T ∪ inputs n) = S ∪ T ∪ inputs n := by ext; simp; tauto
    rw [he,← Set.inter_union_distrib_right] at hb
    have := base E H f r S
    have := base E H f r T
    have := base E H f r (S ∪ T)
    have := base E H f r (S ∩ T)
    omega
  step S o v hv := by
    rw [Set.insert_union]
    have := paid_step (S:=S ∪ inputs n) (o:=o) (v:=v) (r:=r) hd hf (fun i => Or.inl (hv i))
    omega

theorem cheap (hd : Disjoint E H) (hf : Certifies E H f) (r : ℕ) :
    Terminal.Cheap E (price hd hf r) := by
  intro S o v hv hx
  apply Nat.sub_le_sub_right
  rw [Set.insert_union]
  exact free_step hd hf (fun i => Or.inl (hv i)) hx

end Square

end QGCT.Gap.Tuple