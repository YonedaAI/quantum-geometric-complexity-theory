module

public import QGCT.Masking.QueryVectorBatch

/-!
# Sitewise Boolean readouts of arbitrary independent translates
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

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

/-- A label names one site and an arbitrary joint Boolean function of
all output bits from all c translates at that site. -/
structure Reader (I : Type*) (n j c : ℕ) where
  site : I → BitString n
  read : I → (Fin c → BitString j) → Bool

def Reader.row (R : Reader I n j c) (F : BitString n → BitString j)
    (a : Fin c → BitString n) (i : I) : Bool :=
  R.read i (fun u => F (shift (a u) (R.site i)))

theorem Synchronous.sites (h : Synchronous k F G) (S : Finset (BitString n)) (hs : #S≤k) :
    ∃ e : Equiv.Perm (BitString n), ∀ a, ∀ x ∈ S,
      F (shift a x) = G (shift (e a) x) := by
  obtain ⟨e,he⟩ := h _ hs (fun i => (S.equivFin.symm i).val)
  refine ⟨e,fun a x hx => ?_⟩
  simpa using he a (S.equivFin ⟨x,hx⟩)

theorem Synchronous.reader (h : Synchronous k F G) (R : Reader I n j c)
    (S : Finset (BitString n)) (hs : #S≤k) :
    ∃ e : Equiv.Perm (Fin c → BitString n), ∀ a, ∀ i, R.site i ∈ S →
      R.row F a i = R.row G (e a) i := by
  obtain ⟨e,he⟩ := h.sites S hs
  refine ⟨Equiv.piCongrRight (fun _ => e),fun a i hi => ?_⟩
  exact congrArg (R.read i) (funext fun u => he (a u) _ hi)

theorem Synchronous.selected (h : Synchronous k F G) (R : Reader I n j c)
    (S : Finset I) (hs : #(S.image R.site)≤k) :
    ∃ e : Equiv.Perm (Fin c → BitString n), ∀ a, ∀ i ∈ S,
      R.row F a i = R.row G (e a) i := by
  obtain ⟨e,he⟩ := h.reader R _ hs
  exact ⟨e,fun a i hi => he a i (mem_image_of_mem _ hi)⟩

def Reader.observed (R : Reader I n j c) (F : BitString n → BitString j)
    (u : (I → Bool) → ℝ) := ∑ a, u (R.row F a)

theorem Synchronous.test (h : Synchronous k F G) (R : Reader I n j c)
    (S : Finset I) (hs : #(S.image R.site)≤k)
    (u : (I → Bool) → ℝ) (hu : ∀ f g, (∀ i ∈ S, f i = g i) → u f = u g) :
    R.observed F u = R.observed G u := by
  obtain ⟨e,he⟩ := h.selected R S hs
  exact Fintype.sum_equiv e _ _ fun a => hu _ _ (he a)

/-- The equality holds for every coherent experiment, with unrestricted
finite workspace, unitaries, and effect. -/
theorem Synchronous.experiment (h : Synchronous k F G) (R : Reader (BitString m) n j c)
    (E : Experiment m t) (ht : 2*t≤k) :
    R.observed F E.accept = R.observed G E.accept := by
  have hh (u : BooleanFunction m → ℂ) (hu : Expansion (2*t) u) :
      (∑ a, u (R.row F a)) = ∑ a, u (R.row G a) := by
    induction hu with
    | add _ _ ih ih' => rw [sum_add_distrib,sum_add_distrib,ih,ih']
    | supported p S hs hp =>
      obtain ⟨e,he⟩ := h.selected R S (card_image_le.trans (hs.trans ht))
      exact Fintype.sum_equiv e _ _ fun a => hp _ _ (he a)
  open QGCT.Quantum in
    simpa only [Reader.observed,Experiment.accept,prob,Complex.re_sum] using
      congrArg Complex.re (hh _ (expansion_inner (p := fun v => queryRun E.x E.U
        (bitOracle E.Z v) t) (expansion_state E.x E.U t) E.A))

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
