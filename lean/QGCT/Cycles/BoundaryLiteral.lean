module

public import QGCT.Cycles.BoundarySquare

/-!
# Integer affine functions under the strict variation threshold

Each extra bit is constant or a literal of one selected coordinate.
We record which pairs of patterns the bit distinguishes, so a flipped
literal and its original coordinate have identical records.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Signed

open Profiles

variable {I : Type*} [Fintype α] [DecidableEq α]

namespace Boundary

variable {T U V : Finset α} {i j : α} {c a : Weights α} {b : ℤ} {d : ℕ}

def Records (T : Finset α) (p : Option α) (q : Finset α → Prop) :=
  (∀ j, p=some j → j∈T) ∧ ∀ X⊆T, ∀ Y⊆T,
    (q X ↔ q Y) ↔ ∀ j, p=some j → (j∈X ↔ j∈Y)

variable {f : Weights α} {u : α → ℤ}

omit [Fintype α] [DecidableEq α] in
theorem Small.flat (hs : Small T f b) (hb : |b|=1) {x : ℤ}
    (he : ∀ U⊆T,f U=x) : Valid b x := by
  have hh : ∑ U∈T.powerset, score b (f U) = (2:ℤ)^T.card * score b x := by
    rw [sum_congr rfl (g:=fun _ => score b x)
      (fun U hu => congrArg _ (he U (mem_powerset.mp hu))),
      sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  unfold Small at hs
  rw [hh] at hs
  by_contra hn
  have hl := mul_le_mul_of_nonneg_left (score_gap hb hn) (by positivity : (0:ℤ)≤2^T.card)
  have hp : 0<(2:ℤ)^T.card := by positivity
  omega

omit [Fintype α] in
theorem Small.pair (hs : Small T f b) (hb : |b|=1) (hi : i∈T) {x y : ℤ}
    (he : ∀ U⊆T, f U=if i∈U then x else y) : Valid b x ∧ Valid b y := by
  have hh : ∑ U∈T.powerset, score b (f U) =
      (2:ℤ)^(T.erase i).card*(score b y+score b x) := by
    have hw := sum_powerset_insert (notMem_erase i T) (fun U => score b (f U))
    rw [insert_erase hi,← sum_add_distrib] at hw
    rw [hw]
    have ht (U) (hu : U∈(T.erase i).powerset) :
        score b (f U)+score b (f (insert i U))=score b y+score b x := by
      have hu' := (mem_powerset.mp hu).trans (erase_subset _ _)
      have hn := notMem_mono (mem_powerset.mp hu) (notMem_erase _ _)
      rw [he U hu',he _ (insert_subset hi hu')]
      simp [hn]
    rw [sum_congr rfl ht,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  unfold Small at hs
  rw [hh,← card_erase_add_one hi,pow_succ] at hs
  have hh' : score b y+score b x<3 := by
    by_contra! hn
    have hl := mul_le_mul_of_nonneg_left hn (by positivity : (0:ℤ)≤2^(T.erase i).card)
    omega
  have hl := score_pos hb x
  have hr := score_pos hb y
  exact ⟨Classical.byContradiction (fun hn => by have := score_gap hb hn;omega),
    Classical.byContradiction (fun hn => by have := score_gap hb hn;omega)⟩

omit [Fintype α] in
theorem Affine.literal (h : Affine T f u) (hb : |b|=1) (hs : Small T f b) :
    (∀ X⊆T, Valid b (f X)) ∧ ∃ p, Records T p (fun X => f X=0) := by
  by_cases hh : ∃ i∈T,u i≠0
  · obtain ⟨i,hi,hu⟩ := hh
    have he (U) (ht : U⊆T) : f U=if i∈U then f ∅-u i else f ∅ := by
      rw [h.evaluate ht]
      by_cases hi' : i∈U
      · rw [ite_eq_left hi',sum_eq_single_of_mem i hi']
        intro j hj hn
        exact Classical.byContradiction (fun hj' => hn (h.unique hb hs (ht hj) hi hj' hu))
      rw [ite_eq_right hi',sum_eq_zero,sub_zero]
      intro j hj
      exact Classical.byContradiction fun hn => hi' ((h.unique hb hs (ht hj) hi hn hu) ▸ hj)
    obtain ⟨hx,hy⟩ := hs.pair hb hi he
    refine ⟨fun U ht => ?_,some i,fun j h' => by cases h'; exact hi,?_⟩
    · rw [he U ht]
      split <;> assumption
    intro X hX Y hY
    simp only [he X hX,he Y hY,Option.some.injEq,forall_eq',Valid] at hx hy ⊢
    by_cases h₁ : i∈X <;> by_cases h₂ : i∈Y <;> simp [h₁,h₂] <;> omega
  push Not at hh
  have he (U) (ht : U⊆T) : f U=f ∅ := by
    rw [h.evaluate ht,sum_eq_zero (fun i hi => hh i (ht hi)),sub_zero]
  refine ⟨fun U ht => (he U ht).symm ▸ hs.flat hb he,none,by simp,?_⟩
  intro X hX Y hY
  simp [he X hX,he Y hY]

end Boundary

end Signed

end Switching

end QGCT.Cycles
