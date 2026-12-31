module

public import QGCT.Masking.QueryClassicalGate

/-!
# Every adaptive decision is a unit column-mass experiment

The optimal decision for any policy attains its full total variation
gap with one basis vector, permutation gates and a diagonal projector.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Quantum
open Cslib.Quantum (ket norm_ket measureProb_ket)
open scoped Classical

namespace Coherent.ClassicalPath

open Cycles (Policy GateCap Adaptive Outcomes)

variable {n d t c : ℕ} {f g : BooleanFunction n} {L B ε : ℝ}

def simulate (P : Policy n d) (w : BitString d → Bool) (t : ℕ) : Experiment n t where
  Z := BitString d
  x := start P
  unit := norm_ket _
  U := action P
  A := select fun u => w u.1.2
  symm := (select_projection _).isSymmetric
  effect := select_isEffect _

theorem follows (P : Policy n d) (w : BitString d → Bool) (ht : d ≤ t) :
    Follows (simulate P w t) P (weight ∘ w) := by
  intro u y hy
  obtain ⟨b,he,_⟩ := trajectory hy t
  change prob (select fun z : Place n d => w z.1.2) (run P u t) = _
  rw [he,record_full y ht,prob_select_eq_measureProb,measureProb_ket]
  simp [weight]

theorem cap (P : Policy n d) (w : BitString d → Bool) (t : ℕ) (hl : 1 ≤ L) (hb : 1 ≤ B) :
    GateCap (simulate P w t) L B := by
  refine ⟨?_,fun j _ => ⟨zero_le_one.trans hb,?_⟩⟩
  · apply le_trans _ hl
    change ∑ i, ‖start P i‖ ≤ 1
    simp [start,ket,apply_ite Norm.norm]
  have hh (i : Place n d) :
      ∑ k, ‖action P j (EuclideanSpace.basisFun (Place n d) ℂ i) k‖ ≤ 1 := by
    rw [EuclideanSpace.basisFun_apply,action,EuclideanSpace.piLpCongrLeft_single]
    simp [apply_ite Norm.norm]
  exact fun i => (hh i).trans hb

theorem realizes (P : Policy n d) (ht : d ≤ t) (f g : BooleanFunction n) (c : ℕ) :
    ∃ E : Experiment n t, GateCap E 1 1 ∧ Dense.distance E c f g = P.tv f g c :=
  ⟨_,cap P (best P f g c) t le_rfl le_rfl,optimum _ _ _ (follows _ _ ht)⟩

theorem adaptive (hl : 1 ≤ L) (hb : 1 ≤ B)
    (h : Outcomes (fun E : Experiment n t => GateCap E L B) f g c ε) :
    Adaptive f g c t ε := by
  intro d hd P
  rw [← optimum f g c (follows _ _ hd)]
  exact h _ (cap P _ _ hl hb)

theorem of_agrees (h : Free.Agrees f g c t ε) : Adaptive f g c t ε :=
  adaptive (le_refl 1) (le_refl 1) (fun E _ => h.symm E)

end Coherent.ClassicalPath

end QGCT.Masking
