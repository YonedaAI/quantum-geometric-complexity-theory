module

public import QGCT.Catalog.Cost

/-!
# A price with one extra wire

The additional input is promised to equal a specified Boolean function.
Minimize ordinary shared complexity over all simultaneous extensions off
its graph. This is also the largest legal price charging zero to the
full augmented input pool.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Auxiliary

variable {n : ℕ} {S T : Pool m}

/-- Restriction of an entire pool by one substitution. -/
def restrict (φ : BitString m → BitString n) (U : Pool n) : Pool m :=
  (fun F => F ∘ φ) '' U

theorem restrict_mono (φ : BitString m → BitString n) : Monotone (restrict φ) :=
  fun _ _ h => Set.image_mono h

theorem restrict_insert (φ : BitString m → BitString n) (U : Pool n)
    (F : BooleanFunction n) :
    restrict φ (insert F U) = insert (F ∘ φ) (restrict φ U) :=
  Set.image_insert_eq

theorem restrict_singleton (φ : BitString m → BitString n) (F : BooleanFunction n) :
    restrict φ {F} = {F ∘ φ} :=
  Set.image_singleton

/-- No new cost is charged to the source inputs when the chosen
substitutions already have price zero. -/
def pull (p : Price m) (φ : BitString m → BitString n)
    (hz : p.value (restrict φ (inputs n)) = 0) : Price n where
  value := p.value ∘ restrict φ
  mono := p.mono.comp (restrict_mono φ)
  free := hz
  step U o v hv := by
    simp only [Function.comp_apply,restrict_insert]
    exact p.step _ o (fun i => v i ∘ φ) (fun i => ⟨v i,hv i,rfl⟩)

def graph (g : BooleanFunction m) (x : BitString m) : BitString (m+1) := Fin.cons (g x) x

theorem graph_inputs (g : BooleanFunction m) :
    restrict (graph g) (inputs (m+1)) = insert g (inputs m) := by
  ext f
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j,funext fun x => by simp [graph]⟩
  rintro (rfl|⟨i,rfl⟩)
  · exact ⟨_,⟨0,rfl⟩,rfl⟩
  exact ⟨_,⟨i.succ,rfl⟩,funext fun x => by simp [graph]⟩

def Witness (g : BooleanFunction m) (S : Pool m) (k : ℕ) :=
  ∃ U : Pool (m+1), S ⊆ restrict (graph g) U ∧ poolCost U = k

theorem feasible (g : BooleanFunction m) (S : Pool m) : ∃ k, Witness g S k := by
  refine ⟨_,Set.univ,?_,rfl⟩
  intro f _
  refine ⟨fun y => f (fun i => y i.succ),Set.mem_univ _,funext fun x => ?_⟩
  change f (fun i => graph g x i.succ) = f x
  simp [graph]

def cost (g : BooleanFunction m) (S : Pool m) := Nat.find (feasible g S)

theorem cost_spec (g : BooleanFunction m) (S : Pool m) : Witness g S (cost g S) :=
  Nat.find_spec (feasible g S)

theorem cost_le {g : BooleanFunction m} {U : Pool (m+1)} (h : S ⊆ restrict (graph g) U) :
    cost g S ≤ poolCost U :=
  Nat.find_min' (feasible g S) ⟨U,h,rfl⟩

theorem cost_mono (g : BooleanFunction m) : Monotone (cost g) := by
  intro S T h
  obtain ⟨U,hU,hc⟩ := cost_spec g T
  exact (cost_le (h.trans hU)).trans hc.le

theorem cost_zero (g : BooleanFunction m) : cost g (insert g (inputs m)) = 0 := by
  exact Nat.eq_zero_of_le_zero ((cost_le (graph_inputs g).symm.subset).trans
    (optimalPrice (m+1)).free.le)

/-- Exact shared gate price with a single additional input. -/
def price (g : BooleanFunction m) : Price m where
  value := cost g
  mono := cost_mono g
  free := Nat.eq_zero_of_le_zero ((cost_mono g (Set.subset_insert _ _)).trans
    (cost_zero g).le)
  step S o v hv := by
    obtain ⟨U,hU,hc⟩ := cost_spec g S
    have : ∀ i, ∃ F ∈ U, F ∘ graph g = v i := fun i => hU (hv i)
    choose V hV he using this
    have heq : applyGate o V ∘ graph g = applyGate o v := by
      have he' : (fun i => V i ∘ graph g) = v := funext he
      exact congrArg (applyGate o) he'
    rw [← hc]
    refine le_trans (cost_le ?_) ((optimalPrice _).step U o V hV)
    rw [restrict_insert,heq]
    exact Set.insert_subset_insert hU

theorem price_zero (g : BooleanFunction m) : (price g).value {g} = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact ((price g).mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).trans
    (cost_zero g).le

theorem price_greatest {g : BooleanFunction m} (p : Price m)
    (hz : p.value (insert g (inputs m)) = 0) (S : Pool m) :
    p.value S ≤ (price g).value S := by
  obtain ⟨U,hU,hc⟩ := cost_spec g S
  have hz' : p.value (restrict (graph g) (inputs (m+1))) = 0 := by rw [graph_inputs,hz]
  exact (p.mono hU).trans ((greatest_price U (pull p (graph g) hz')).trans hc.le)

/-- A shared pool already supplying all inputs and the additional wire
can simulate the promised circuit with no extra gates. -/
theorem substitute {g : BooleanFunction m} (f : BooleanFunction m)
    (φ : BitString n → BitString m) (Y : Pool n)
    (hx : ∀ i, (fun x => φ x i) ∈ Y) (hg : g ∘ φ ∈ Y) :
    poolCost (insert (f ∘ φ) Y) ≤ poolCost Y + (price g).value {f} := by
  let p : Price m :=
    { value := fun S => poolCost (Y ∪ restrict φ S) - poolCost Y
      mono := fun _ _ h => Nat.sub_le_sub_right
        ((optimalPrice n).mono (Set.union_subset_union Set.Subset.rfl (restrict_mono φ h))) _
      free := by
        have hi : restrict φ (inputs m) ⊆ Y := by
          rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
          exact hx i
        rw [Set.union_eq_self_of_subset_right hi,Nat.sub_self]
      step := by
        intro S o v hv
        rw [restrict_insert,Set.union_insert]
        have h : poolCost (insert (applyGate o v ∘ φ) (Y ∪ restrict φ S)) ≤
            poolCost (Y ∪ restrict φ S) + 1 :=
          (optimalPrice n).step _ o (fun i => v i ∘ φ) (fun i => Or.inr ⟨_,hv i,rfl⟩)
        omega }
  have hz : p.value (insert g (inputs m)) = 0 := by
    have hi : restrict φ (insert g (inputs m)) ⊆ Y := by
      rw [restrict_insert]
      refine Set.insert_subset hg ?_
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      exact hx i
    change poolCost (Y ∪ restrict φ (insert g (inputs m))) - poolCost Y = 0
    rw [Set.union_eq_self_of_subset_right hi,Nat.sub_self]
  have h := price_greatest p hz {f}
  change poolCost (Y ∪ restrict φ {f}) - poolCost Y ≤ _ at h
  rw [restrict_singleton,Set.union_singleton] at h
  omega

end Auxiliary

end QGCT.Catalog
