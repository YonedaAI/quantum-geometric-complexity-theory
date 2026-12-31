module

public import QGCT.Masking.QueryVectorGLAssembly

/-!
# Equal-sized label classes admit common slot coordinates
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

variable [DecidableEq J] {c : ℕ}

def UniformLabels (F : I → J) (c : ℕ) :=
  ∀ a, #(labelClass F a) = c

omit [DecidableEq I] in
theorem UniformLabels.largest (h : UniformLabels F c) (a : J) : Largest F a :=
  fun b => (h b).le.trans (h a).ge

omit [DecidableEq I] in
theorem UniformLabels.chart (h : UniformLabels F c) :
    ∃ e : I ≃ J × Fin c, ∀ x, (e x).1 = F x := by
  let w := fun a => Fintype.equivFinOfCardEq (show Fintype.card (labelClass F a) = c by
    simpa using h a)
  let e := fun x => (F x,w (F x) ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  let r := fun z : J × Fin c => ((w z.1).symm z.2).val
  have hl : Function.LeftInverse r e := by intro x;simp [r,e]
  have hr : Function.RightInverse r e := by
    rintro ⟨a,b⟩
    have ht (z : labelClass F a) : e z.val = (a,w a z) := by
      have he : F z.val = a := (mem_filter.mp z.property).2
      have hv (d) (hd : F z.val = d) :
          e z.val = (d,w d ⟨z.val,mem_filter.mpr ⟨mem_univ _,hd⟩⟩) := by subst d;rfl
      exact hv a he
    change e ((w a).symm b).val = _
    rw [ht,Equiv.apply_symm_apply]
  exact ⟨⟨e,r,hl,hr⟩,fun _ => rfl⟩

omit [DecidableEq I] in
theorem UniformLabels.card [Fintype J] (h : UniformLabels F c) :
    Fintype.card I = Fintype.card J * c := by
  obtain ⟨e,_⟩ := h.chart
  simpa using Fintype.card_congr e

omit [DecidableEq I] in
theorem UniformLabels.tensor {Q : Type*} [Fintype Q] [DecidableEq Q]
    (h : UniformLabels F c) :
    UniformLabels (fun z : Q → I => F ∘ z) (c^Fintype.card Q) := by
  intro a
  rw [product_class]
  simp [show ∀ j, #(labelClass F j) = c from h]

omit [DecidableEq I] [DecidableEq J] in
theorem chart_partition {L : Type*} [DecidableEq L] [Nontrivial J]
    (e : I ≃ J × L) (h : ∀ x, (e x).1 = F x) :
    Partitioned F (Prod.snd ∘ e) := by
  refine ⟨fun x y hf hg => e.injective (Prod.ext (by simpa only [h]) hg),fun z => ?_⟩
  obtain ⟨a,b,hab⟩ := exists_pair_ne J
  apply one_lt_card.mpr
  refine ⟨e.symm (a,z),?_,e.symm (b,z),?_,?_⟩
  · simp [labelClass]
  · simp [labelClass]
  exact e.symm.injective.ne (by simp [hab])

omit [DecidableEq I] [DecidableEq J] in
theorem chart_tensor {L Q : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq L]
    [Nontrivial J] [Nonempty Q] (e : I ≃ J × L) (h : ∀ x, (e x).1 = F x) :
    Partitioned (fun z : Q → I => F ∘ z) (fun z => (Prod.snd ∘ e) ∘ z) := by
  let b : (Q → I) ≃ (Q → J) × (Q → L) := {
    toFun z := (F ∘ z,(Prod.snd ∘ e) ∘ z)
    invFun v i := e.symm (v.1 i,v.2 i)
    left_inv z := by funext i;simp [← h]
    right_inv v := by ext i <;> simp [← h] }
  exact chart_partition b (fun _ => rfl)


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
