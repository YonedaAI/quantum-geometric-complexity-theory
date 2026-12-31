module

public import QGCT.Transport.CycleSpan
public import QGCT.Transport.Agreement

/-!
# Matching a linear reference on an invariant subspace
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

variable [Fintype I]

def restrictedGraph (W : Submodule ℂ (I → ℂ)) (P : Matrix I I ℂ) : Submodule ℂ (Pairs I) :=
  (W.comap (LinearMap.fst ℂ _ _)) ⊓ P.mulVecLin.graph

theorem mem_restricted {W : Submodule ℂ (I → ℂ)} {P : Matrix I I ℂ} {z : Pairs I} :
    z ∈ restrictedGraph W P ↔ z.1 ∈ W ∧ P *ᵥ z.1 = z.2 := by
  change (_ ∧ _ = _) ↔ _
  exact and_congr_right' eq_comm

def Agrees (F G : I → L) (P : Matrix I I ℂ) (W : Submodule ℂ (I → ℂ)) :=
  ∀ x ∈ W, ∀ b, Vanish F b x ↔ Vanish G b (P *ᵥ x)

theorem agrees_iff (F G : I → L) (P : Matrix I I ℂ) (W : Submodule ℂ (I → ℂ)) :
    Agrees F G P W ↔ Compatible F G (restrictedGraph W P) := by
  constructor
  · intro h z hz b
    obtain ⟨hx,he⟩ := mem_restricted.mp hz
    rw [← he]
    exact h _ hx b
  · intro h x hx b
    exact h (x,P *ᵥ x) (mem_restricted.mpr ⟨hx,rfl⟩) b

theorem reference_mem (P : Matrix I I ℂ) (W : Submodule ℂ (I → ℂ)) (x : W) :
    paircol (frame W) (P * frame W) x ∈ restrictedGraph W P :=
  mem_restricted.mpr ⟨x.property,rfl⟩

theorem agreement_ker {P U : Matrix I I ℂ} {x : I → ℂ} :
    x ∈ LinearMap.ker (U-P).mulVecLin ↔ U *ᵥ x = P *ᵥ x := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero]
end QGCT.Transport
