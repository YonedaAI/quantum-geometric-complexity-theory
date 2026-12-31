module

public import QGCT.Quantum.TripodGates

/-!
# Resolving a shared second reader by two controlling pins

If a repeated reader feeds the primary merge, its two fixed operands pay for the merge. If it feeds the terminal directly, both user labels are pinned to the terminal's controlling bit. This fixes the terminal and allows the primary merge to be discarded instead.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}

variable (ht : 2*(k+1)^t+2 < m)

namespace Fan

variable (D : Fan A k t y) {v v' v'' : ↥(users C y)}

def HitsTop := ∃ v, D.Repeated v ∧ Feeds C (D.mate v) y

def removed := if D.HitsTop then D.shape.merge else y

lemma pair_mate (ne : v ≠ v') (e : D.mate v = D.mate v') :
    Pair C (D.mate v) (.input (D.label v)) (.input (D.label v')) :=
  (D.mate_open v).binary.both (D.reads v) (e.symm ▸ D.reads v')
    (fun h => ne (D.injective (Wire.input.inj h)))

lemma fixed_mate (h : D.Repeated v) :
    ∃ c, Preset C D.bits D.labels (.gate (D.mate v)) c := by
  obtain ⟨_,v',ne,e⟩ := h
  exact ⟨_,(D.preset v).pair (D.preset v') (D.pair_mate ne e)⟩

lemma stem (h : Leaf A k t y (D.mate v)) : Stem A (D.label v) := by
  obtain ⟨i,hi,ei⟩ := mem_first.mp h.1
  refine ⟨(D.arm v).mem,(D.arm v).free,?_,v.val,D.mate v,D.ne v,D.raw v,D.reads v⟩
  intro r er
  refine ⟨(D.arm v).open1 er,?_⟩
  rcases (D.arm v).pair (D.reads v) (D.ne v) er with e|e
  · rw [e]
    exact (D.arm v).clear
  rw [e]
  exact (retained hi).safe.tail ei

lemma same_bit (f : Rigid A) (h : Leaf A k t y (D.mate v)) (e : Feeds C (D.mate v) y) :
    bit C v.val = bit C y := by
  have h₁ := f.seed_different (D.stem h) (D.reads v) (D.raw v) (D.ne v).symm
    e (safe_layer f (in_layer D.mem))
  have h₂ := f.seed_opposite (D.stem h) (D.reads v) e (safe_layer f (in_layer D.mem))
  exact (show ∀ a b c : Bool, a ≠ b → a ≠ c → b = c by decide) _ _ _ h₁ h₂

lemma fixed_top_input (f : Rigid A) (h : D.Repeated v) (e : Feeds C (D.mate v) y) :
    Preset C D.bits D.labels (.gate (D.mate v)) (bit C y) := by
  have hl := D.shared_leaf h
  have hb := D.same_bit f hl e
  obtain ⟨_,v',ne,eq⟩ := h
  have hb' := D.same_bit (v:=v') f (eq ▸ hl) (eq ▸ e)
  intro x hx
  rw [(D.pair_mate ne eq).eval,D.preset v _ hx,D.preset v' _ hx,hb,hb',logic_same]

lemma fixed_top (f : Rigid A) (h : D.HitsTop) :
    Preset C D.bits D.labels (.gate y) (bit C y) := by
  obtain ⟨v,hv,ev⟩ := h
  exact (D.fixed_top_input f hv ev).force (open_layer (in_layer D.mem)).binary ev

lemma saved_merge (h : D.Repeated v) (hn : D.shape.merge ≠ D.removed) :
    Redundant C D.bits D.labels D.shape.merge := by
  have ne : ¬ D.HitsTop := fun e => hn (ite_eq_left e).symm
  obtain ⟨c,hc⟩ := D.fixed_mate h
  obtain ⟨g,hg,eg⟩ := (D.shared_leaf h).2
  rcases hg with rfl|⟨hg,ev⟩
  · exact (ne ⟨v,h,eg⟩).elim
  exact hc.saved ((D.shape.one_merge hg ev) ▸ eg)

lemma removed_mem : D.removed ∈ D.gates := by
  by_cases h : D.HitsTop
  · rw [removed,ite_eq_left h]
    obtain ⟨v,hv,_⟩ := h
    have := D.alt_mem v
    rwa [alt,ite_eq_left hv] at this
  rw [removed,ite_eq_right h]
  exact D.terminal_mem

lemma sealed (f : Rigid A) (e : Feeds C D.removed g) :
    g ∈ D.gates ∧ ∃ b, Preset C D.bits D.labels (.gate g) b := by
  by_cases h : D.HitsTop
  · rw [removed,ite_eq_left h] at e
    rw [double_unique f D.shape.double D.shape.feeds _ e]
    exact ⟨D.terminal_mem,_,D.fixed_top f h⟩
  rw [removed,ite_eq_right h] at e
  let v : ↥(users C y) := ⟨g,mem_users.mpr e⟩
  exact ⟨D.user_mem v,_,D.force v⟩

lemma saved (f : Rigid A) (hg : g ∈ D.gates) (hn : g ≠ D.removed) :
    Redundant C D.bits D.labels g := by
  rcases D.cases_gates hg with rfl|h|⟨v,rfl⟩|⟨v,rfl⟩
  · have hi : D.HitsTop := Classical.byContradiction fun e => hn (ite_eq_right e).symm
    obtain ⟨v,hv,ev⟩ := hi
    exact (D.fixed_top_input f hv ev).saved ev
  · let v : ↥(users C y) := ⟨g,h⟩
    exact (D.preset v).saved (D.raw v)
  · by_cases e : D.Repeated v
    · rw [alt,ite_eq_left e] at hn ⊢
      exact D.saved_merge e hn
    rw [alt,ite_eq_right e]
    exact (D.preset v).saved (D.reads v)
  exact (D.force v).saved (D.sends v)

end Fan

end QGCT.Quantum.Tripod
