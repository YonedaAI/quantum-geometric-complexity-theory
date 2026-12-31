module

public import QGCT.Cycles.Signals
public import QGCT.Cycles.CutRank

/-!
# The equality case for the compulsory rank of a cylinder

A maximal family of fixed vectors of the transpose permits arbitrary
initial data on the first layer. Each coefficient then propagates only
within its stage class.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}
variable {D : Network α X} {π : Equiv.Perm X}

open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber (LabelSupport)

variable [Fintype X] [DecidableEq X] {K : Type*} [Field K]
  {A : Matrix (Row D) (Row D) K}

def FixedSpace (A : Matrix (Row D) (Row D) K) :=
  (A.transpose-1).mulVecLin.ker

def restrictFirst (A : Matrix (Row D) (Row D) K) :
    FixedSpace A →ₗ[K] (X → K) where
  toFun f x := f.val (0,x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem previous_sum (h : LabelSupport ((labels D π).source S) ((labels D π).target S) A)
    (f : FixedSpace A) (i : Fin (D.length+1)) (j : Row D)
    (hi : finRotate _ i=j.1) : f.val j = ∑ x, A (i,x) j*f.val (i,x) := by
  have hf := f.property
  change f.val ∈ (A.transpose-1).mulVecLin.ker at hf
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.sub_mulVec,Matrix.one_mulVec,
    sub_eq_zero] at hf
  refine (congrFun hf j).symm.trans ?_
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fintype.sum_prod_type]
  apply sum_eq_single_of_mem i (mem_univ _)
  intro k _ hk
  apply sum_eq_zero
  intro x _
  by_cases hx : A (k,x) j=0
  · rw [hx,zero_mul]
  exact (hk ((finRotate _).injective
    ((congrArg (fun z => z.1.1) (h (k,x) j hx)).symm.trans hi.symm))).elim

theorem first_injective (h : LabelSupport ((labels D π).source S) ((labels D π).target S) A) :
    Function.Injective (restrictFirst A) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro f hf
  have hv (k) (hk : k<D.length+1) (x : X) : f.val (⟨k,hk⟩,x)=0 := by
    induction k generalizing x with
    | zero => exact congrFun hf x
    | succ k ih =>
      have hh : k<D.length := Nat.lt_of_succ_lt_succ hk
      rw [previous_sum h f ⟨k,by omega⟩ _ (finRotate_of_lt hh)]
      exact sum_eq_zero fun z _ => by rw [ih (by omega) z,mul_zero]
  exact Subtype.ext (funext fun ⟨i,x⟩ => hv i.val i.isLt x)

theorem first_surjective (h : LabelSupport ((labels D π).source S) ((labels D π).target S) A)
    (hr : (A-1).rank=D.length*Fintype.card X) :
    Function.Surjective (restrictFirst A) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp (first_injective h)
  have hd := (A.transpose-1).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,← Matrix.transpose_one (α:=K) (n:=Row D),
    ← Matrix.transpose_sub,Matrix.rank_transpose,hr,Module.finrank_pi,Fintype.card_prod,
    Fintype.card_fin,Nat.add_mul,one_mul] at hd
  rw [Matrix.transpose_sub,Matrix.transpose_one] at hd
  rw [Module.finrank_pi]
  exact Nat.add_left_cancel hd

theorem across_last (h : LabelSupport ((labels D π).source S) ((labels D π).target S) A)
    (f : FixedSpace A) (x : X) : f.val (0,π x) =
      A (Fin.last D.length,x) (0,π x)*f.val (Fin.last D.length,x) := by
  rw [previous_sum h f (Fin.last D.length) _ finRotate_last]
  apply sum_eq_single_of_mem x (mem_univ _)
  intro y _ hy
  by_cases hn : A (Fin.last D.length,y) (0,π x)=0
  · rw [hn,zero_mul]
  have he := h _ _ hn
  rw [target_eq,cylinder_last] at he
  exact (hy (π.injective (congrArg (fun z => z.1.2) he).symm)).elim

/-- At the compulsory cost, any array of initial data admits simultaneous
linear transfer with a diagonal rescaling at the boundary. -/
theorem equality_transfer
    (h : D.length*Fintype.card X ∈ ranks K (labels D π) S) (u : X → Y → K) :
    ∃ v, Evolves S D u v ∧ ∀ y, ∃ c : K, ∀ i, u (π y) i=c*v y i := by
  obtain ⟨A,ha,hr⟩ := h
  choose f hf using (fun i => first_surjective ha hr (fun x => u x i))
  let z := fun (k : ℕ) (x : X) (i : Y) =>
    (f i).val ((⟨min k D.length,by omega⟩ : Fin (D.length+1)),x)
  have hz (k) (hk : k≤D.length) (x : X) (i : Y) :
      z k x i=(f i).val (⟨k,by omega⟩,x) := by simp [z,min_eq_left hk]
  have h0 : z 0=u := by
    funext x i
    rw [hz 0 (by omega)]
    exact congrFun (hf i) x
  refine ⟨z D.length,?_,fun y => ⟨A.val (Fin.last D.length,y) (0,π y),fun i => ?_⟩⟩
  · rw [← h0]
    apply Evolves.of_schedule
    intro k hk y
    let j : Fin (D.length+1) := ⟨k+1,by omega⟩
    refine ⟨fun x => A.val (⟨k,by omega⟩,x) (j,y),?_,?_⟩
    · intro x hx
      have he := ha _ _ hx
      rw [target_eq,cylinder_step _ _ k hk,source_tag,source_tag] at he
      exact (congrArg (fun t => (t.1.2,t.2)) he).symm
    intro i
    simp only [hz (k+1) hk,hz k (Nat.le_of_lt hk)]
    exact previous_sum ha (f i) ⟨k,by omega⟩ _ (finRotate_of_lt hk)
  rw [← h0,hz 0 (by omega),hz D.length le_rfl]
  exact across_last ha (f i) y

end Switching

end QGCT.Cycles
