module

public import QGCT.Masking.QueryVectorGLFractional

/-!
# Grouping columns into distinct-label blocks of size at least two
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

open Matrix QGCT.GeometricComplexity
namespace Fiber

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {F G : I → J} {U : GL I K} {V : Matrix I I K}

variable [DecidableEq J]

/-- The target number of blocks is the cardinality of a largest fibre. -/
def labelClass (F : I → J) (a : J) := univ.filter fun x => F x = a

def Largest (F : I → J) (a : J) :=
  ∀ b, #(labelClass F b) ≤ #(labelClass F a)

def Partitioned {L : Type*} [DecidableEq L] (F : I → J) (g : I → L) :=
  (∀ x y, F x = F y → g x = g y → x = y) ∧
  ∀ z, 2 ≤ #(labelClass g z)

variable {a : J}

omit [DecidableEq I] in
theorem Largest.colour (ha : Largest F a) :
    ∃ c : I → labelClass F a, ∀ x y, F x = F y → c x = c y → x = y := by
  have hh (b : J) : Nonempty (labelClass F b ↪ labelClass F a) :=
    Function.Embedding.nonempty_of_card_le (by simpa using ha b)
  let e := fun b => Classical.choice (hh b)
  let c := fun x => e (F x) ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine ⟨c,fun x y he hc => ?_⟩
  let x' : labelClass F (F y) := ⟨x,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have h : c x = e (F y) x' := by
    have ht (d) (hd : F x = d) :
        c x = e d ⟨x,mem_filter.mpr ⟨mem_univ _,hd⟩⟩ := by subst d;rfl
    exact ht _ he
  rw [h] at hc
  exact congrArg Subtype.val ((e (F y)).injective hc)

theorem Largest.partition (ha : Largest F a) (hs : 2*#(labelClass F a) ≤ Fintype.card I) :
    ∃ g : I → labelClass F a, Partitioned F g := by
  let S := labelClass F a
  obtain ⟨c,hc⟩ := ha.colour
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show
    Fintype.card S ≤ Fintype.card (↥(Sᶜ : Finset I)) by
      rw [Fintype.card_coe,Fintype.card_coe,card_compl]; unfold S;omega)
  let b := fun j : J => fun x : S => if j=a then x.val else (e x).val
  have hi (j) : Function.Injective (b j) := by
    by_cases h : j=a
    · simp [b,h]
    simpa [b,h,Function.comp_def] using (Subtype.val_injective.comp e.injective)
  have hh (j) : ∃ σ : Equiv.Perm S, ∀ x : S, F (b j x) = j → σ (c (b j x)) = x := by
    let A := {x : S // F (b j x) = j}
    have hf : Function.Injective (fun x : A => c (b j x.val)) := by
      intro x y he
      exact Subtype.ext (hi j (hc _ _ (x.property.trans y.property.symm) he))
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
      (fun x : A => c (b j x.val)) (fun x : A => x.val) hf Subtype.val_injective
    exact ⟨σ,fun x hx => hσ ⟨x,hx⟩⟩
  choose σ hσ using hh
  let g := fun x => σ (F x) (c x)
  refine ⟨g,fun x y he hg => ?_,fun x => one_lt_card.mpr ?_⟩
  · apply hc _ _ he
    unfold g at hg
    rw [he] at hg
    exact (σ (F y)).injective hg
  have ha' : F x.val = a := (mem_filter.mp x.property).2
  have he : F (e x).val ≠ a := fun h => mem_compl.mp (e x).property
    (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨x.val,mem_filter.mpr ⟨mem_univ _,?_⟩,(e x).val,mem_filter.mpr
    ⟨mem_univ _,?_⟩,fun h => he ((congrArg F h.symm).trans ha')⟩
  · simpa [g,b,ha'] using hσ a x (by simp [b,ha'])
  simpa [g,b,he] using hσ (F (e x).val) x (by simp [b,he])


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
