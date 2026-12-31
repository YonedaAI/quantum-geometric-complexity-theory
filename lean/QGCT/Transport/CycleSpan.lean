module

public import QGCT.Transport.Relations

/-!
# A single span of simultaneously rotated columns
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transport

open Matrix
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
variable {I J L K : Type*} {F G : I → L}

variable {A : Type*}

/-- Pull back both vectors by the same map. -/
def pullback (f : I → I) : Module.End ℂ (Pairs I) where
  toFun z := (z.1 ∘ f,z.2 ∘ f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def paircol (S P : Matrix I J ℂ) (j : J) : Pairs I := (S.col j, P.col j)

def cycleSpan (ρ : A → I → I) (S P : Matrix I J ℂ) :=
  Submodule.span ℂ (Set.range (fun t : A × J => pullback (ρ t.1) (paircol S P t.2)))

variable {ρ : A → I → I} {S P : Matrix I J ℂ}

lemma rotated_mem (ρ : A → I → I) (S P : Matrix I J ℂ) (a : A) (j : J) :
    pullback (ρ a) (paircol S P j) ∈ cycleSpan ρ S P :=
  Submodule.subset_span ⟨(a,j),rfl⟩

lemma cycle_le {R : Submodule ℂ (Pairs I)}
    (h : ∀ (a : A) (j : J), pullback (ρ a) (paircol S P j) ∈ R) : cycleSpan ρ S P ≤ R := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,j⟩,rfl⟩
  exact h a j

lemma paircol_mem [One A] (e : ∀ i, ρ 1 i = i) (j : J) :
    paircol S P j ∈ cycleSpan ρ S P := by
  have h := rotated_mem ρ S P 1 j
  rw [show ρ 1 = id from funext e] at h
  exact h

lemma cycle_stable [Mul A] (e : ∀ a b i, ρ b (ρ a i) = ρ (a*b) i)
    (a : A) (z : Pairs I) (hz : z ∈ cycleSpan ρ S P) :
    pullback (ρ a) z ∈ cycleSpan ρ S P := by
  have h : cycleSpan ρ S P ≤ (cycleSpan ρ S P).comap (pullback (ρ a)) := by
    apply cycle_le
    intro b j
    have he : pullback (ρ a) (pullback (ρ b) (paircol S P j)) =
        pullback (ρ (a*b)) (paircol S P j) := by
      change (S.col j ∘ (ρ b ∘ ρ a),P.col j ∘ (ρ b ∘ ρ a)) = _
      rw [show ρ b ∘ ρ a = ρ (a*b) from funext (e a b)]
      rfl
    exact Submodule.mem_comap.mpr (he.symm ▸ rotated_mem ρ S P (a*b) j)
  exact h hz

theorem graph_contains [Fintype I] (U : Matrix I I ℂ)
    (hc : ∀ a : A, ∀ x, U *ᵥ (x ∘ ρ a) = (U *ᵥ x) ∘ ρ a)
    (he : U * S = P) (z : Pairs I) (hz : z ∈ cycleSpan ρ S P) : U *ᵥ z.1 = z.2 := by
  let R := LinearMap.ker
    ((U.mulVecLin.comp (LinearMap.fst ℂ _ (I → ℂ))) - LinearMap.snd ℂ _ _)
  have h : cycleSpan ρ S P ≤ R := by
    apply cycle_le
    intro a j
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    change U *ᵥ (S.col j ∘ ρ a) = (P.col j ∘ ρ a)
    rw [hc, ← he]
    rfl
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h hz))
end QGCT.Transport
