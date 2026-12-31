module

public import QGCT.Gap.CubeWeights

/-!
# A two-row coverage function on intervals of a four-cube

An order-preserving map sends each edge to a possibly long
interval. Charge that edge whenever some wire drops somewhere in
the interval. A new charge after negation forces a strict rise
between the endpoints of the interval.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.FourCube

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {S T : Pool n} {f : BooleanFunction n}

structure Diagram (n : ℕ) where
  point : Vertex → BitString n
  mono : Monotone point
  mirror_point : ∀ x, point (mirror x) = mirror (point x)

namespace Diagram

variable (Dg : Diagram n)

def flat (S : Pool n) (e : Edge) :=
  ∀ x y, Dg.point e.lo ≤ x → x ≤ y → y ≤ Dg.point e.hi → precedes S x y

def hit (S : Pool n) (e : Edge) := if Dg.flat S e then 0 else 1

def score (S : Pool n) := weight (Dg.hit S)

def read (f : BooleanFunction n) (x : Vertex) := f (Dg.point x)

theorem read_dual (hf : SelfDual f) : SelfDual (Dg.read f) := by
  intro x
  rw [read,Dg.mirror_point,hf]
  rfl

theorem flat_mono {e : Edge} (h : S ⊆ T) (ht : Dg.flat T e) : Dg.flat S e :=
  fun x y h₁ h₂ h₃ => (ht x y h₁ h₂ h₃).restrict h

theorem flat_union (S T : Pool n) (e : Edge) :
    Dg.flat (S ∪ T) e ↔ Dg.flat S e ∧ Dg.flat T e := by
  refine ⟨fun h => ⟨Dg.flat_mono Set.subset_union_left h,Dg.flat_mono Set.subset_union_right h⟩,?_⟩
  exact fun h x y ha hb hc => prec_union.mpr ⟨h.1 x y ha hb hc,h.2 x y ha hb hc⟩

theorem hit_mono : Monotone Dg.hit := by
  intro S T h e
  by_cases he : Dg.flat T e
  · simp [hit,he,Dg.flat_mono h he]
  simp [hit,he]
  split <;> omega

theorem score_mono : Monotone Dg.score := weight_mono.comp Dg.hit_mono

theorem score_le (S : Pool n) : Dg.score S ≤ 72 := by
  rw [← weight_one]
  apply weight_mono
  intro e
  simp [hit]
  split <;> omega

theorem hit_square (S T : Pool n) (e : Edge) :
    Dg.hit (S ∪ T) e + Dg.hit (S ∩ T) e ≤ Dg.hit S e + Dg.hit T e := by
  by_cases hs : Dg.flat S e
  · simp [hit,Dg.flat_union,hs,Dg.flat_mono (T := S) Set.inter_subset_left hs]
  by_cases ht : Dg.flat T e
  · simp [hit,Dg.flat_union,ht,Dg.flat_mono (T := T) Set.inter_subset_right ht]
  simp only [hit,Dg.flat_union,hs,ht,false_and,ite_false]
  split <;> omega

theorem square (S T : Pool n) :
    Dg.score (S ∪ T) + Dg.score (S ∩ T) ≤ Dg.score S + Dg.score T := by
  unfold score
  rw [← weight_add,← weight_add]
  exact weight_mono (Dg.hit_square S T)

theorem score_inputs : Dg.score (inputs n) = 0 := by
  have hh : Dg.hit (inputs n) = fun _ => 0 := by
    funext e
    apply ite_eq_left
    rintro x y _ h _ _ ⟨i,rfl⟩
    exact Bool.le_iff_imp.mp (h i)
  rw [score,hh,weight_zero]

theorem score_hull (S : Pool n) : Dg.score (hull 2 S) = Dg.score S := by
  apply le_antisymm _ (Dg.score_mono (hull_extensive 2 S))
  apply weight_mono
  intro e
  by_cases hs : Dg.flat S e
  · have hh : Dg.flat (hull 2 S) e := fun x y ha hb hc => (hs x y ha hb hc).hull
    simp [hit,hs,hh]
  simp [hit,hs]
  split <;> omega

theorem score_invariant : ProfileInvariant 2 Dg.score := by
  intro S T h
  rw [← Dg.score_hull S,profile_eq_iff.mp h,Dg.score_hull]

theorem scores_neg (hf : f ∈ S) :
    Dg.score (insert (fun x => !(f x)) S) ≤ Dg.score S + weight (up (Dg.read f)) := by
  let T := insert (fun x => !(f x)) S
  unfold score
  rw [← weight_add]
  apply weight_mono
  intro e
  by_cases ht : Dg.flat T e
  · rw [hit,ite_eq_left ht]
    exact Nat.zero_le _
  by_cases hs : Dg.flat S e
  · have h₁ : f (Dg.point e.lo) = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      apply ht
      rintro x y hl hm hu g (rfl | hg)
      · have hh := hs _ _ le_rfl hl (hm.trans hu) f hf he
        simp [hh]
      exact hs x y hl hm hu g hg
    have h₂ : f (Dg.point e.hi) = true := by
      apply Bool.eq_true_of_not_eq_false
      intro he
      apply ht
      rintro x y hl hm hu g (rfl | hg)
      · have hh : f y = false := Bool.eq_false_iff.mpr fun hy =>
          Bool.false_ne_true (he.symm.trans (hs _ _ (hl.trans hm) hu le_rfl f hf hy))
        simp [hh]
      exact hs x y hl hm hu g hg
    change Dg.hit T e ≤ _
    simp [hit,ht,hs,up,read,rise,h₁,h₂]
  change Dg.hit T e ≤ _
  simp [hit,ht,hs]

theorem scores_drop (hf : f ∈ S) :
    weight (up fun x => !(Dg.read f x)) ≤ Dg.score S := by
  apply weight_mono
  intro e
  by_cases hs : Dg.flat S e
  · have hm := hs _ _ le_rfl (Dg.mono e.lt.le) le_rfl f hf
    cases hx : f (Dg.point e.lo) <;> cases hy : f (Dg.point e.hi) <;>
      simp [hit,hs,up,read,rise,hx,hy] at hm ⊢
  simp [hit,hs,up,rise,Bool.toNat_le]

theorem scores_other (S : Pool n) (o : Op) (ho : o ≠ .not)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    Dg.score (insert (applyGate o v) S) ≤ Dg.score S := by
  apply weight_mono
  intro e
  by_cases hs : Dg.flat S e
  · have ht : Dg.flat (insert (applyGate o v) S) e := by
      rintro x y hl hm hu g (rfl | hg)
      · have h := hs x y hl hm hu
        cases o with
        | not => contradiction
        | const => exact id
        | and =>
          change (v 0 x && v 1 x) = true → (v 0 y && v 1 y) = true
          simp only [Bool.and_eq_true]
          exact fun he => ⟨h _ (hv 0) he.1,h _ (hv 1) he.2⟩
        | or =>
          change (v 0 x || v 1 x) = true → (v 0 y || v 1 y) = true
          simp only [Bool.or_eq_true]
          exact Or.imp (h _ (hv 0)) (h _ (hv 1))
      exact hs x y hl hm hu g hg
    simp [hit,hs,ht]
  simp [hit,hs]
  split <;> omega

end Diagram

end QGCT.Gap.Slices.FourCube
