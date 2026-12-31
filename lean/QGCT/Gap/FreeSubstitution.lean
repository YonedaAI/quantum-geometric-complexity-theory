module

public import QGCT.Gap.FanShape

/-!
# Free substitutions act on entire profile batches

A map of cubes whose coordinates belong to the input hull at
depth d can be substituted throughout a run at unchanged cost.
The image of an intersection can be smaller than the intersection
of the images. A free discard implements precisely this step.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

def FreeSubstitution {n m : ℕ} (d : ℕ) (u : BitString m → BitString n) : Prop :=
  substitute u (inputs n) ⊆ hull d (inputs m)

namespace FreeSubstitution

variable {n m d c : ℕ} {u : BitString m → BitString n} {A B : Multiset (Pool n)}

theorem two (hm : Monotone u) (hd : ∀ x, u (mirror x) = mirror (u x)) :
    FreeSubstitution 2 u := by
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  apply (dual_hull (dual_inputs m)).mpr
  exact ⟨fun x => congrFun (hd x) i,fun _ _ h =>
    Bool.le_iff_imp.mp (hm (h.le Set.Subset.rfl) i)⟩

theorem exchange (d : ℕ) (u : BitString m → BitString n) (S T : Pool n) :
    Run (invariantRules m d) ({substitute u S}+{substitute u T})
      ({substitute u (S ∪ T)}+{substitute u (S ∩ T)}) 0 := by
  rw [show substitute u (S ∪ T) = substitute u S ∪ substitute u T from Set.image_union _ _ _]
  have hh : substitute u (S ∩ T) ⊆ substitute u S ∩ substitute u T :=
    Set.subset_inter (Set.image_mono Set.inter_subset_left) (Set.image_mono Set.inter_subset_right)
  exact visible_run _ ((exchange_run _ _).trans ((discard_run hh).left _))

theorem move (hu : FreeSubstitution d u) {e : Move (Pool n)}
    (he : e ∈ invariantRules n d) :
    Run (invariantRules m d) (e.take.map (substitute u)) (e.give.map (substitute u)) e.cost := by
  rcases (mem_profileRules _).mp he with ⟨a,ha,rfl⟩ | ⟨S,f,hf,rfl⟩
  · rcases (mem_rules _).mp ha with rfl | ⟨S,T,hs,rfl⟩ | ⟨S,T,rfl⟩ | ⟨S,o,v,hv,rfl⟩
    · simp only [scaleMove,seed,Multiset.map_singleton,substitute,Set.image_empty,one_mul]
      exact (visible_run _ (seed_run _)).trans (hull_run hu)
    · simp only [scaleMove,Batch.discard,Multiset.map_singleton,one_mul]
      exact visible_run _ (discard_run (Set.image_mono hs))
    · simp only [scaleMove,Batch.exchange,Multiset.map_add,Multiset.map_singleton,one_mul]
      exact exchange d u S T
    simp only [scaleMove,gate,Multiset.map_singleton,one_mul,substitute,Set.image_insert_eq]
    exact visible_run _ (gate_run (substitute u S) o (fun i => v i ∘ u) (fun i => ⟨v i,hv i,rfl⟩))
  simp only [hiddenMove,Multiset.map_singleton,substitute,Set.image_insert_eq]
  exact hidden_run (substitute_hull u hf)

theorem run (hu : FreeSubstitution d u) (h : Run (invariantRules n d) A B c) :
    Run (invariantRules m d) (A.map (substitute u)) (B.map (substitute u)) c := by
  induction h with
  | refl => exact .refl _
  | cons e he Z _ ih =>
    rw [Multiset.map_add] at ih ⊢
    exact ((hu.move he).right _).trans ih

theorem cost (hu : FreeSubstitution d u) (S : Pool n) (N : ℕ) :
    invariantCost d (substitute u S) N ≤ invariantCost d S N := by
  have hh := hu.run (cost_spec (profile_access _ d 1 0) S N)
  have hz : substitute u ∅ = ∅ := Set.image_empty _
  simp only [Multiset.map_nsmul,Multiset.map_singleton,hz] at hh
  exact cost_le hh

theorem single (hu : FreeSubstitution d u) (f : BooleanFunction n) (N : ℕ) :
    invariantCost d {f ∘ u} N ≤ invariantCost d {f} N := by
  simpa only [substitute,Set.image_singleton] using hu.cost {f} N

variable {b : ℕ} {p : SubmodPrice m b}

/-- Pull back the entire family of profile-invariant submodular prices. -/
def price (hu : FreeSubstitution d u) (hp : ProfileInvariant d p.value) : SubmodPrice n b where
  value S := p.value (substitute u S)
  mono _ _ h := p.mono (Set.image_mono h)
  free := Nat.eq_zero_of_le_zero ((p.mono hu).trans ((hp.hull_eq _).trans p.free).le)
  submod S T := by
    rw [show substitute u (S ∪ T) = substitute u S ∪ substitute u T from Set.image_union _ _ _]
    have hh : substitute u (S ∩ T) ⊆ substitute u S ∩ substitute u T :=
      Set.subset_inter (Set.image_mono Set.inter_subset_left) (Set.image_mono Set.inter_subset_right)
    exact (Nat.add_le_add_left (p.mono hh) _).trans (p.submod _ _)
  step S o v hv := by
    simp only [substitute,Set.image_insert_eq]
    exact p.step (substitute u S) o (fun i => v i ∘ u) (fun i => ⟨v i,hv i,rfl⟩)

theorem invariant (hu : FreeSubstitution d u) (hp : ProfileInvariant d p.value) :
    ProfileInvariant d (hu.price hp).value := by
  intro S T h
  apply hp
  intro x
  have he (W : Pool n) : profile x (substitute u W) = profile (u ∘ x) W := by
    rw [profile,substitute,Set.image_image]
    rfl
  rw [he,he,h]

theorem spectrum (hu : FreeSubstitution d u) (hp : ProfileInvariant d p.value)
    (f : BooleanFunction n) :
    ∃ q : SubmodPrice n b, ProfileInvariant d q.value ∧ q.value {f} = p.value {f ∘ u} := by
  refine ⟨hu.price hp,hu.invariant hp,?_⟩
  simp only [price,substitute,Set.image_singleton]

end FreeSubstitution

end QGCT.Gap.Slices
