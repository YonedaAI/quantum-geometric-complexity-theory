module

public import QGCT.Intersection.Blocks
public import QGCT.Intersection.Vectors

/-!
# Prescribed dimensions of all intersection measurements
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

namespace Family

variable (f : Family X H) {r : Set X → ℕ}

def encode (r : Set X → ℕ) (A : Set X) :
    (Fin (r A) → ℝ) →ₗ[ℝ] Stack H (r Set.univ) where
  toFun c := WithLp.toLp 2 (fun i => if h : i.val < r A then c ⟨i.val,h⟩ • f.dir A else 0)
  map_add' c d := by
    ext i
    by_cases h : i.val < r A <;> simp [h,add_smul]
  map_smul' a c := by
    ext i
    by_cases h : i.val < r A <;> simp [h, mul_smul]

theorem encode_apply (A : Set X) (c : Fin (r A) → ℝ) (i : Fin (r Set.univ)) :
    f.encode r A c i = if h : i.val < r A then c ⟨i.val,h⟩ • f.dir A else 0 := rfl

theorem encode_inj (hr : Monotone r) (A : Set X) :
    Function.Injective (f.encode r A) := by
  intro c d h
  funext j
  let i : Fin (r Set.univ) := ⟨j.val, j.isLt.trans_le (hr (Set.subset_univ _))⟩
  have he := congrArg (fun x : Stack H (r Set.univ) => x i) h
  have hn : f.dir A ≠ 0 := norm_pos_iff.mp (by rw [f.unit]; norm_num)
  apply smul_left_injective ℝ hn
  simpa [encode_apply, i, j.isLt] using he

theorem stack_range (hr : Monotone r) (A : Set X) :
    LinearMap.range (f.stack r A) = LinearMap.range (f.encode r A) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨fun i => inner ℝ (f.dir A) (x ⟨i.val,i.isLt.trans_le (hr (Set.subset_univ _))⟩), ?_⟩
    ext i
    by_cases h : i.val < r A <;> simp [stack_apply, layer, encode_apply, h, ray_apply]
  · rintro ⟨c,rfl⟩
    refine ⟨f.encode r A c, ?_⟩
    ext i
    by_cases h : i.val < r A <;>
      simp [stack_apply, layer, encode_apply, h, ray_apply, f.unit]

theorem rank (hr : Monotone r) (A : Set X) :
    (f.lift hr).rank A = r A := by
  change finrank ℝ (LinearMap.range (f.stack r A)) = _
  rw [f.stack_range hr A, LinearMap.finrank_range_of_inj (f.encode_inj hr A)]
  simp

end Family

theorem realize [Fintype X] {r : Set X → ℕ} (hr : Monotone r) :
    ∃ L : ProjectiveLift X ℝ (Stack (Space X) (r Set.univ)) sharp, L.rank = r :=
  ⟨(standard X).lift hr, funext ((standard X).rank hr)⟩
end QGCT.Intersection
