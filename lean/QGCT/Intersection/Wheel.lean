module

public import QGCT.Intersection.Ternary
public import QGCT.Intersection.BitSwitch
public import QGCT.Intersection.TripleTrace

/-!
# Symmetric marginals of the switched transversal experiment
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

open Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q D M S : End 𝕜 H} {δ η : ℝ}

variable {I : Type*} [Fintype I] [DecidableEq I]

namespace Wheel

variable (L : ProjectiveLift (I × Fin 3) 𝕜 H δ)
variable (w : I → Fin 3) (i : I)

abbrev A (x : I → Bool) := L.obs (left w x)
abbrev B (i : I) (b : Bool) := L.obs (right w i b)
abbrev C (i : I) (b : Bool) := L.obs (point w i b)

def side (i : I) := 𝔼 x : I → Bool, tr (B L w i (x i) * C L w i (x i))

omit [Fintype I] [DecidableEq I] in
theorem translate_A (x : I → Bool) :
    tr (A L w x * C L w i (x i)) =
      tr (L.obs (graph (w+jumps x)) * L.obs {(i,(w+jumps x) i)}) := rfl

omit [Fintype I] in
theorem translate_B (x : I → Bool) :
    tr (B L w i (x i) * C L w i (x i)) =
      tr (L.obs (graph (w+pulse i (x i))) * L.obs {(i,(w+pulse i (x i)) i)}) := by
  simp only [B, C, right, point,Pi.add_apply, pulse,Function.update_self]

theorem shift_average (f : (I → Fin 3) → ℝ) (s : I → Fin 3) :
    (𝔼 y, f (y+s)) = 𝔼 y, f y :=
  Fintype.expect_equiv (Equiv.addRight s) (fun y => f (y+s)) f (fun _ => rfl)

theorem interchange :
    (𝔼 y, side L y i) = 𝔼 y, score (A L y) (C L y) i := by
  unfold side score
  rw [expect_comm,expect_comm (s:=univ) (t:=univ)
    (fun y (x : I → Bool) => tr (A L y x * C L y i (x i)))]
  refine expect_congr rfl fun x _ => ?_
  let f (y : I → Fin 3) := tr (L.obs (graph y) * L.obs {(i,y i)})
  simp only [translate_A,translate_B]
  exact (shift_average f (pulse i (x i))).trans (shift_average f (jumps x)).symm

theorem local_score [FiniteDimensional 𝕜 H] {c : ℝ} (hδ : δ ≤ sharp)
    (hc : ∀ v, tr (C L w i v) = c) :
    5*sharp^2*c ≤ 2*(score (A L w) (C L w) i + side L w i) +
      score (A L w) (B L w) i := by
  have hl (x : I → Bool) := overlap_five L hδ (meet w i x)
  have ht := expect_le_expect (s:=univ) fun x _ => hl x
  change (𝔼 x : I → Bool, 5*sharp^2*tr (C L w i (x i))) ≤ _ at ht
  simp only [hc,Fintype.expect_const,expect_add_distrib,← Finset.mul_expect] at ht
  exact ht

end Wheel
end QGCT.Intersection
