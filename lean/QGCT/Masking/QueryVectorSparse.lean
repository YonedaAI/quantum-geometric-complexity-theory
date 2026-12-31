module

public import QGCT.Masking.QueryVectorReference

/-!
# A universal face for simultaneous outputs at every admissible width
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

/-- The number of active addresses is independent of the lengths of
the exceptional branch tests. -/
structure Sparse (m l : ℕ) (J : Encoder n j) : Prop where
  adjusts : J.Adjusts 3
  shared : Local m J.base
  reference : poolCost (coordinates J.base) ≤ 2*(productCost j+4*j)+j*(2*n+6*l)+2*l
  control : size J.mask ≤ 1+2*n+2*l
  rows : Noise.weight J.mask = 2^((4+l)*j)

theorem sparse_seed {K : Type*} [Field K] [Algebra (ZMod 2) K] {B : BinaryBasis j K}
    (hb : IsPower B) (hm : 4*j≤m) : Sparse m 0 (seed B 3) := by
  refine ⟨seed_adjusts B 3,local_all (by omega) _,(shared_seed hb).trans (by omega),?_,?_⟩
  · have hh : size (seed B 3).mask ≤ 1 :=
      (Synthesis.const (s:=inputs (3*j+j)) true).complexity_le
    omega
  simp only [seed,Noise.weight,filter_true,card_univ]
  simp [BitString,show 3*j+j=4*j by omega]

theorem Sparse.extend {J : Encoder n j} (h : Sparse m l J) (hp : j+p≤m) :
    Sparse m (l+1) (J.extend p) := by
  refine ⟨J.extend_adjusts h.adjusts p,J.local_extend h.shared hp,(J.reference p).trans ?_,
    (J.mask_cost p).trans (by have := h.control;omega),?_⟩
  · have hh := h.reference
    nlinarith only [hh,Nat.zero_le (j*j)]
  rw [J.weight,h.rows,← pow_add,show j+(4+l)*j=(4+(l+1))*j by ring]

theorem sparse [NeZero j] (hm : 4*j≤m) (hn : (4+l)*j≤n) (hu : n≤4*j+l*m) :
    ∃ J : Encoder n j, Sparse m l J := by
  induction l generalizing n with
  | zero =>
    simp only [zero_mul,add_zero] at hn hu
    rw [show n=3*j+j by omega]
    obtain ⟨B,hB⟩ := exists_power_word j
    exact ⟨_,sparse_seed hB hm⟩
  | succ l ih =>
    rw [← add_assoc,Nat.succ_mul] at hn
    rw [Nat.succ_mul l m] at hu
    have hm' : (4+l)*j ≤ 4*j+l*m := by
      rw [add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    let p := min (m-j) (n-(4+l)*j-j)
    have hp : j+p≤m := by unfold p;omega
    have hl : (4+l)*j≤n-(j+p) := by unfold p;omega
    have ht : n-(j+p)≤4*j+l*m := by unfold p;omega
    obtain ⟨J,hJ⟩ := ih hl ht
    have hh := hJ.extend hp
    have he : n-(j+p)+(j+p)=n := by unfold p;omega
    exact he ▸ (show ∃ J : Encoder (n-(j+p)+(j+p)) j, Sparse m (l+1) J from ⟨_,hh⟩)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
