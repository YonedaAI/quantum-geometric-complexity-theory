module

public import QGCT.Gap.Gates

/-!
# When a price ignores correlations between selector slices

Fix a family of input restrictions. A wire is locally available if
each restriction agrees with some wire already present, allowing that
wire to vary from slice to slice. The local increment bound measures
how much can be charged for restoring the missing correlations.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {ι : Type*} {m n r b δ : ℕ} {p : Pool m → ℕ} {φ : ι → BitString n → BitString m}
  {S T : Pool m} {f : BooleanFunction m}

def slice (φ : ι → BitString n → BitString m) (i : ι) (S : Pool m) : Pool n :=
  (fun f => f ∘ φ i) '' S

theorem slice_mono (φ : ι → BitString n → BitString m) (i : ι) :
    Monotone (slice φ i) := fun _ _ h => Set.image_mono h

def Seen (φ : ι → BitString n → BitString m) (S : Pool m) (f : BooleanFunction m) : Prop :=
  ∀ i, f ∘ φ i ∈ slice φ i S

theorem Seen.mono (h : Seen φ S f) (hs : S ⊆ T) : Seen φ T f :=
  fun i => slice_mono φ i hs (h i)

def Invariant (φ : ι → BitString n → BitString m) (p : Pool m → ℕ) : Prop :=
  ∀ S T, (∀ i, slice φ i S = slice φ i T) → p S = p T

def LocalBound (φ : ι → BitString n → BitString m) (p : Pool m → ℕ) (δ : ℕ) : Prop :=
  ∀ S f, Seen φ S f → p (insert f S) ≤ p S + δ

theorem Invariant.local_zero (h : Invariant φ p) : LocalBound φ p 0 := by
  intro S f hf
  apply le_of_eq
  rw [add_zero]
  apply h
  intro i
  rw [slice,Set.image_insert_eq]
  exact Set.insert_eq_of_mem (hf i)

structure GateBudget (p : Pool m → ℕ) (b : ℕ) : Prop where
  mono : Monotone p
  free : p (inputs m) = 0
  step (S : Pool m) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction m)
    (hv : ∀ j, v j ∈ S) : p (insert (applyGate o v) S) ≤ p S + b

theorem price_budget (p : Price m) : GateBudget p.value 1 := ⟨p.mono,p.free,p.step⟩
theorem submod_budget (p : SubmodPrice m b) : GateBudget p.value b := ⟨p.mono,p.free,p.step⟩

structure Independent (φ : ι → BitString n → BitString m) : Prop where
  disjoint : Function.Injective (fun q : ι × BitString n => φ q.1 q.2)
  projections : ∀ i, inputs n ⊆ slice φ i (inputs m)

theorem Independent.pack (h : Independent φ) (v : ι → BooleanFunction n) :
    ∃ f : BooleanFunction m, ∀ i, f ∘ φ i = v i := by
  let w := fun q : ι × BitString n => v q.1 q.2
  let c := fun _ : BitString m => false
  exact ⟨Function.extend (fun q : ι × BitString n => φ q.1 q.2) w c,
    fun i => funext fun x => h.disjoint.extend_apply w c (i,x)⟩

/-- All assignments to the left r coordinates are kept as separate slices. -/
def tags (r n : ℕ) : BitString r → BitString n → BitString (r+n) := Fin.append

theorem tags_independent (r n : ℕ) : Independent (tags r n) := by
  constructor
  · rintro ⟨s,x⟩ ⟨t,y⟩ he
    change Fin.append s x = Fin.append t y at he
    have hs : s = t := funext fun i => by
      simpa only [Fin.append_left] using congrFun he (Fin.castAdd n i)
    have hx : x = y := funext fun i => by
      simpa only [Fin.append_right] using congrFun he (Fin.natAdd r i)
    exact Prod.ext hs hx
  · intro s
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨Fin.natAdd r i,rfl⟩,funext fun x => Fin.append_right s x i⟩

theorem Independent.seen_coord (h : Independent φ) (σ : ι → Fin n) :
    ∃ f : BooleanFunction m, Seen φ (inputs m) f ∧ ∀ i, f ∘ φ i = fun x => x (σ i) := by
  obtain ⟨f,hf⟩ := h.pack (fun i x => x (σ i))
  refine ⟨f,fun i => ?_,hf⟩
  rw [hf]
  exact h.projections _ ⟨σ i,rfl⟩

theorem LocalBound.add_aux (h : LocalBound φ p δ) (v : Fin r → BooleanFunction m)
    (hv : ∀ j, Seen φ S (v j)) (A : Finset (Fin r)) :
    p (S ∪ v '' (A : Set (Fin r))) ≤ p S + A.card * δ := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hm := h _ _ ((hv i).mono (Set.subset_union_left (t := v '' (A : Set (Fin r)))))
    rw [coe_insert,Set.image_insert_eq,Set.union_insert,card_insert_of_notMem hi,Nat.succ_mul]
    omega

theorem LocalBound.add (h : LocalBound φ p δ) (v : Fin r → BooleanFunction m)
    (hv : ∀ j, Seen φ S (v j)) : p (S ∪ Set.range v) ≤ p S + r * δ := by
  simpa using h.add_aux v hv univ

theorem LocalBound.execute (h : LocalBound φ p δ) (hp : GateBudget p b)
    (o : Op) (v : Fin (signature.Arity o) → BooleanFunction m) (hv : ∀ j, Seen φ S (v j)) :
    p (insert (applyGate o v) (S ∪ Set.range v)) ≤ p S + signature.Arity o * δ + b :=
  (hp.step _ o v (fun j => Or.inr ⟨j,rfl⟩)).trans (Nat.add_le_add_right (h.add v hv) _)

end QGCT.Gap.Slices
