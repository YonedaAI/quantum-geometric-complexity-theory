module

public import QGCT.Gap.TupleProbeSites

/-!
# Compiling actual shared programs without mixed gates

The property of avoiding a new mixed gate persists upon
enlarging the available pool. Consequently a clean semantic
extension can be appended to the literal shared program.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Probe

open PairTests.Isolation (Static)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}
  {U V W : Pool (n+(k+1))} {x y z : BooleanFunction (n+(k+1))}
  {i j : Fin (k+1)} {c t : ℕ}

variable {o : Op} {w : Fin (signature.Arity o) → BooleanFunction (n+(k+1))}

def Clean (U : Pool (n+(k+1))) (g : ℕ) :=
  ∃ p : Program signature (n+(k+1)) g, U ⊆ available interpretation p ∧ sites p = ∅

theorem Mixed.restrict (h : Mixed V z) (hu : U ⊆ V) : Mixed U z := by
  obtain ⟨hs,i,⟨hl,hn⟩,hj⟩ := h
  refine ⟨hs,i,⟨hl,?_⟩,hj⟩
  rcases hn with hn|⟨hi,hn⟩
  · exact Or.inl (fun x hx => hn x (hu hx))
  exact Or.inr ⟨hi,fun x hx => hn x (hu hx)⟩

theorem Clean.weaken (h : Clean U c) (hv : V ⊆ U) : Clean V c := by
  obtain ⟨p,hp,hc⟩ := h
  exact ⟨p,hv.trans hp,hc⟩

theorem Clean.extend (h : Clean U c) (hw : ∀ i, w i ∈ U) (he : applyGate o w = z)
    (hz : ¬ Mixed U z) : Clean (insert z U) (c+1) := by
  obtain ⟨p,hp,hc⟩ := h
  have hh (i) : ∃ a, p.wireFunction interpretation a = w i := hp (hw i)
  choose a ha using hh
  let l : Line signature (n+(k+1)) c := ⟨o,a⟩
  have hs : signal p l = z := (congrArg (applyGate o) (funext ha)).trans he
  refine ⟨p.gate l,?_,?_⟩
  · rw [← hs]
    exact (Set.insert_subset_insert hp).trans (retain p l)
  rw [sites,hs,ite_eq_right (fun hm => hz (hm.restrict hp)),hc]

theorem up_program (k : ℕ) (p : Program signature n c) :
    Clean (up k (available interpretation p)) c := by
  induction p with
  | empty =>
    have hs : available interpretation (.empty : Program signature n 0) ⊆ inputs n := by
      rintro _ ⟨w,rfl⟩
      cases w with
      | input i => exact ⟨i,rfl⟩
      | gate i => exact Fin.elim0 i
    refine ⟨.empty,(up_mono k hs).trans ?_,rfl⟩
    rw [up_inputs]
    exact inputs_subset_available _
  | @gate d p l ih =>
    let w := fun i => p.wireFunction interpretation (l.wires i)
    let z := lift k (applyGate l.op w)
    have he : Clean (insert z (up k (available interpretation p))) (d+1) := by
      apply ih.extend (o:=l.op) (w:=fun i => lift k (w i))
        (fun i => Or.inr ⟨_,⟨l.wires i,rfl⟩,rfl⟩) rfl
      rintro ⟨⟨i,hi⟩,_⟩
      exact hi ((lift_pin (applyGate l.op w) (mark i)).trans
        (lift_pin (applyGate l.op w) (blank k)).symm)
    apply he.weaken
    apply (up_mono k (PairTests.available_step p l)).trans
    rw [up,Set.image_insert_eq,Set.union_insert]
    exact Set.Subset.rfl

theorem clean_old (k : ℕ) (S : Pool n) : Clean (up k S) (poolCost S) := by
  obtain ⟨p,hp⟩ := poolCost_spec S
  exact (up_program k p).weaken (up_mono _ hp)


end Probe

end QGCT.Gap.Tuple
