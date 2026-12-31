module

public import QGCT.Masking.QueryVectorGLOrder

/-!
# Counting orders that put a given output label first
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

variable [Fintype J] [DecidableEq J]

def priority (σ : Equiv.Perm J) (x : J) := Fintype.equivFin J (σ x)

def leads (A : Finset J) (x : J) (σ : Equiv.Perm J) :=
  ∀ y ∈ A, priority σ y ≤ priority σ x

theorem lead_swap {A : Finset J} {x y : J} (hx : x∈A) (hy : y∈A) :
    #{σ | leads A x σ} ≤ #{σ | leads A y σ} := by
  let e := Equiv.swap x y
  apply card_le_card_of_injOn (fun σ => e.trans σ)
  · intro σ hs
    refine mem_filter.mpr ⟨mem_univ _,fun z hz => ?_⟩
    change priority σ (e z) ≤ priority σ (e y)
    rw [show e y = x by simp [e]]
    apply (mem_filter.mp hs).2
    by_cases h : z=x
    · rw [h];simpa [e] using hy
    by_cases h' : z=y
    · rw [h'];simpa [e] using hx
    rwa [show e z=z from Equiv.swap_apply_of_ne_of_ne h h']
  intro σ _ τ _ he
  apply Equiv.ext
  intro z
  obtain ⟨v,rfl⟩ := e.surjective z
  exact DFunLike.congr_fun he v

theorem lead_count {A : Finset J} {x : J} (hx : x ∈ A) :
    Fintype.card (Equiv.Perm J) ≤ #A * #{σ | leads A x σ} := by
  let L := fun y => univ.filter (leads A y)
  have hs : univ ⊆ A.biUnion L := by
    intro σ _
    obtain ⟨y,hy,hm⟩ := exists_max_image A (priority σ) ⟨x,hx⟩
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,hm⟩⟩
  rw [← card_univ]
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
    (sum_le_sum (s:=A) fun y hy => lead_swap hy hx)

omit [DecidableEq J] in
theorem priority_lt {A : Finset J} {x y : J} {σ : Equiv.Perm J}
    (h : leads A x σ) (hy : y∈A) (hne : y≠x) : priority σ y < priority σ x :=
  lt_of_le_of_ne (h y hy) (fun he => hne
    (σ.injective ((Fintype.equivFin J).injective he)))


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
