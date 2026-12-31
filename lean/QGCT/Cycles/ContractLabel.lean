module

public import QGCT.Cycles.ContractMatrix

/-!
# Exact rank transport when a label forces one transition
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Contract

variable {I J L K : Type*}

open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber (LabelSupport)

variable [Fintype I] [DecidableEq I]

def Locked (P : BinaryPool α I J) (x y : I) : Prop :=
  ∀ S, P.source S x=P.target S y ∧
    (∀ z, P.source S z=P.target S y → z=x) ∧
    (∀ z, P.source S x=P.target S z → z=y)

def splice (P : BinaryPool α (Option I) J) (t : I) : BinaryPool α I J where
  F i := P.F (some i)
  G i := P.G (if i=t then none else some i)
  left a i := P.left a (some i)
  right a i := P.right a (if i=t then none else some i)

variable {P : BinaryPool α (Option I) J} {t : I} [Field K] {c : K}
  {A : Matrix (Option I) (Option I) K} {B : Matrix I I K}

omit [Fintype I] in
theorem insert_support (h : Locked P none (some t))
    (hb : LabelSupport ((splice P t).source S) ((splice P t).target S) B) :
    LabelSupport (P.source S) (P.target S) (insertStep t c B) := by
  rintro (_|i) (_|j) hx
  · exact (hx rfl).elim
  · have hn : B t j≠0 := (mul_ne_zero_iff.mp hx).2
    have he : P.source S (some j)=P.target S (if t=t then none else some t) := hb _ _ hn
    simpa only [ite_true] using he
  · by_cases hi : i=t
    · rw [hi];exact (h S).1
    exact (hx (by simp [insertStep,hi])).elim
  by_cases hi : i=t
  · exact (hx (by simp [insertStep,hi])).elim
  have hn : B i j≠0 := by simpa [insertStep,hi] using hx
  have he : P.source S (some j)=P.target S (if i=t then none else some i) := hb _ _ hn
  simpa only [ite_eq_right hi] using he

def eraseStep (t : I) (c : K) (A : Matrix (Option I) (Option I) K) : Matrix I I K :=
  Matrix.of fun i j => if i=t then c*A none (some j) else A (some i) (some j)

omit [Fintype I] in
theorem erase_support (ha : LabelSupport (P.source S) (P.target S) A) :
    LabelSupport ((splice P t).source S) ((splice P t).target S) (eraseStep t c A) := by
  intro i j hx
  change P.source S (some j)=P.target S (if i=t then none else some i)
  by_cases hi : i=t
  · rw [ite_eq_left hi]
    apply ha
    exact (mul_ne_zero_iff.mp (by simpa [eraseStep,hi] using hx :
      c*A none (some j)≠0)).2
  rw [ite_eq_right hi]
  exact ha _ _ (by simpa [eraseStep,hi] using hx)

theorem locked_entry (h : Locked P none (some t))
    (ha : LabelSupport (P.source S) (P.target S) A) (hu : IsUnit A) :
    A (some t) none≠0 := by
  intro hz
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (fun _ => 1)
  have hh : (A *ᵥ x) (some t)=0 := by
    apply sum_eq_zero
    intro i _
    change A (some t) i*x i=0
    by_cases he : A (some t) i=0
    · rw [he,zero_mul]
    rw [(h S).2.1 i (ha _ _ he),hz,zero_mul]
  exact one_ne_zero ((congrFun hx (some t)).symm.trans hh)

theorem insert_erase (h : Locked P none (some t))
    (ha : LabelSupport (P.source S) (P.target S) A) (hu : IsUnit A) :
    insertStep t (A (some t) none) (eraseStep t (A (some t) none) A)=A := by
  have hc := locked_entry h ha hu
  ext (_|i) (_|j)
  · exact (show A none none=0 from by
      by_contra hn
      have he := (h S).2.2 none (ha _ _ hn)
      contradiction).symm
  · simp [insertStep,eraseStep,inv_mul_cancel_left₀ hc]
  · by_cases hi : i=t
    · simp [insertStep,hi]
    have hz : A (some i) none=0 := by
      by_contra hn
      exact hi (Option.some.inj ((h S).2.2 _ (ha _ _ hn)))
    simp [insertStep,hi,hz]
  by_cases hi : i=t
  · subst i
    have hz : A (some t) (some j)=0 := by
      by_contra hn
      have he := (h S).2.1 _ (ha _ _ hn)
      contradiction
    simp [insertStep,hz]
  simp [insertStep,eraseStep,hi]

theorem splice_iff (h : Locked P none (some t)) (r : ℕ) :
    r∈ranks K P S ↔ ∃ s∈ranks K (splice P t) S, r=s+1 := by
  constructor
  · rintro ⟨A,ha,rfl⟩
    have hc := locked_entry h ha A.isUnit
    have he := insert_erase h ha A.isUnit
    let B := eraseStep t (A.val (some t) none) A.val
    have hb : IsUnit B := (step_unit (t:=t) hc).mp (by rw [he];exact A.isUnit)
    refine ⟨(B-1).rank,⟨hb.unit,erase_support ha,rfl⟩,?_⟩
    exact (congrArg (fun M => (M-1).rank) he.symm).trans (step_rank hc t B)
  rintro ⟨s,⟨B,hb,rfl⟩,rfl⟩
  have hu := (step_unit (t:=t) (one_ne_zero : (1:K)≠0)).mpr B.isUnit
  exact ⟨hu.unit,insert_support h hb,step_rank one_ne_zero t B.val⟩

end Contract

end Switching

end QGCT.Cycles
