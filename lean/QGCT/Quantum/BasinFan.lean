module

public import QGCT.Quantum.BasinFanout

/-!
# When all but at most one user read a block label

Distinct users carry distinct raw labels and feed distinct successor
gates. A coincidence between a mate and a successor determines the
block by following its two gate operands backwards.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Basin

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

open QGCT.Quantum.Tripod (inner)

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

open QGCT.Quantum.Tripod (Preset Redundant Bypass Further Pruned preset_input open_layer
  safe_layer Pointer distinct obstacles Points stubs obstacle_count)

/-- Each user of the terminal has one raw argument with a second reader
and a unique successor. -/
structure Fan (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y : Fin C.size) where
  mem : y ∈ terminals A k t
  narrow : (external A k t y).card ≤ 1
  label : ↥(users C y) → Fin (m*m)
  mate : ↥(users C y) → Fin C.size
  succ : ↥(users C y) → Fin C.size
  arm : ∀ v, Arm A (label v) v.val
  ne : ∀ v, v.val ≠ mate v
  reads : ∀ v, Reads C (label v) (mate v)
  sends : ∀ v, Feeds C v.val (succ v)

lemma fan (f : Rigid A) (hy : y ∈ terminals A k t) (hn : (external A k t y).card ≤ 1) :
    Nonempty (Fan A k t y) := by
  choose i hi using fun v : ↥(users C y) =>
    Reclaim.arm f (reserved_user hy (mem_users.mp v.property))
  choose r nr hr using fun v => (hi v).another
  choose s es using fun v => ((hi v).open1 (hi v).reads).next f.normal
  exact ⟨⟨hy,hn,i,r,s,hi,nr,hr,es⟩⟩

namespace Fan

variable (D : Fan A k t y) {v v' : ↥(users C y)}

lemma receives (v : ↥(users C y)) : Feeds C y v.val := mem_users.mp v.property

lemma raw (v : ↥(users C y)) : Reads C (D.label v) v.val := (D.arm v).reads

lemma unique_raw (e : Reads C i v.val) : i = D.label v := by
  rcases other (D.raw v) (receives v) (by intro h;contradiction) e with h|h
  · exact Wire.input.inj h
  contradiction

lemma internal (h : v.val ∈ rows A k t y) : Owner A k t y (D.label v) := by
  obtain ⟨i,hi,ei⟩ := mem_first.mp h
  exact D.unique_raw ei ▸ mem_owners.mp hi

lemma inner_mate (h : v.val ∈ rows A k t y) : Leaf A k t y (D.mate v) := by
  obtain ⟨r,er,ir⟩ := (D.internal h).2
  have ne : r ≠ v.val := fun e => (er.early D.mem).not_ge ((before (receives v)).le.trans_eq e.symm)
  exact ((D.arm v).pair (D.reads v) (D.ne v) ir).resolve_left ne ▸ er

include D in
lemma one_out (ne : v ≠ v') (h : v.val ∉ rows A k t y) : v'.val ∈ rows A k t y := by
  by_contra h'
  exact ne (Subtype.ext (card_le_one.mp D.narrow _ (mem_sdiff.mpr ⟨v.property,h⟩)
    _ (mem_sdiff.mpr ⟨v'.property,h'⟩)))

lemma same_mate (e : D.mate v = D.mate v') (h : v.val ∈ rows A k t y)
    (h' : v'.val ∈ rows A k t y) (f : Rigid A) : v = v' := by
  have he := (independent f).distinct _ (D.internal h).1 _ (D.internal h').1 _
    (D.reads v) (e.symm ▸ D.reads v')
  apply Subtype.ext
  have eq : Reads C (D.label v) v'.val := he.symm ▸ D.raw v'
  refine ((D.arm v).pair (D.reads v) (D.ne v) eq).resolve_right ?_ |>.symm
  intro h
  exact D.ne v' (h.trans e)

lemma internal_diff (h : v.val ∈ rows A k t y) (ne : v ≠ v') : D.label v ≠ D.label v' := by
  intro e
  have eq : Reads C (D.label v) v'.val := e.symm ▸ D.raw v'
  have he := ((D.arm v).pair (D.reads v) (D.ne v) eq).resolve_left
    (fun h => ne (Subtype.ext h.symm))
  exact ((D.inner_mate h).early D.mem).not_ge ((before (receives v')).le.trans_eq he)

lemma injective : Function.Injective D.label := by
  intro v v' e
  by_contra ne
  by_cases h : v.val ∈ rows A k t y
  · exact D.internal_diff h ne e
  exact D.internal_diff (D.one_out ne h) (Ne.symm ne) e.symm

include D in
lemma user_open (v : ↥(users C y)) : OpenGate A v.val := (D.arm v).open1 (D.raw v)
lemma mate_open (v) : OpenGate A (D.mate v) := (D.arm v).open1 (D.reads v)
lemma succ_open (v) : OpenGate A (D.succ v) := (D.arm v).clear.gate (D.sends v)
lemma private_user (v) : Sole C v.val (D.succ v) := (D.arm v).unique (D.sends v)

lemma later (v) : y < D.succ v := (before (receives v)).trans (before (D.sends v))

lemma not_user (v) : D.mate v ∉ users C y := by
  intro e
  let v' : ↥(users C y) := ⟨D.mate v,e⟩
  have he := D.unique_raw (v:=v') (D.reads v)
  exact D.ne v (congrArg Subtype.val (D.injective he))

lemma succ_free (f : Rigid A) (v) : D.succ v ∉ reserved A := by
  intro he
  obtain ⟨_,a⟩ := Reclaim.arm f he
  exact a.no_private (D.sends v) (D.private_user v) (D.user_open v)

lemma different (f : Rigid A) : Function.Injective D.succ := by
  intro v v' e
  by_contra ne
  have h : Feeds C v'.val (D.succ v) := e.symm ▸ D.sends v'
  exact distinct f.normal (D.user_open v).binary (D.user_open v').binary
    (D.succ_open v).binary (D.raw v) (D.raw v') (receives v) (receives v')
    (D.sends v) h (fun e => ne (Subtype.ext e)) (D.private_user v) (D.user_open v).out

end Fan

namespace Fan

variable (D : Fan A k t y) {v v' : ↥(users C y)}

def Clear := ∀ v v', D.mate v ≠ D.succ v'

lemma mate_arm (h : Safe A 1 (.gate (D.mate v))) : Arm A (D.label v) (D.mate v) :=
  ⟨(D.arm v).toFrame,(D.arm v).mem,(D.arm v).free,D.reads v,
    ⟨v.val,(D.ne v).symm,D.raw v⟩,fun {_} => (D.arm v).open1,h⟩

lemma failed (hn : ¬ D.Clear) : ∃ w ∈ obstacles A, Points C y w := by
  unfold Clear at hn
  push Not at hn
  obtain ⟨v,v',eq⟩ := hn
  have h : Feeds C v'.val (D.mate v) := eq.symm ▸ D.sends v'
  have nv : v.val ∉ rows A k t y := by
    intro hv
    exact ((D.inner_mate hv).early D.mem).not_ge ((D.later v').le.trans_eq eq.symm)
  have ne : v ≠ v' := by
    intro e
    subst v'
    exact (D.arm v).no_direct (D.raw v) h (D.reads v)
  have si := (D.internal (D.one_out ne nv)).1
  refine ⟨.gate (D.mate v),?_,D.mate v,v'.val,D.label v,D.label v',
    rfl,D.reads v,h,D.raw v',receives v'⟩
  by_cases he : D.mate v ∈ covered A
  · exact mem_union_right _ (mem_image_of_mem _
      (mem_sdiff.mpr ⟨he,(D.mate_open v).outside⟩))
  have hp : Wire.gate (D.mate v) ∈ incoming A := by
    by_contra e
    have hs : Safe A 1 (.gate (D.mate v)) := away (mt gate_inside.mp he) (by
      intro j hj
      rw [show j = 0 by omega]
      exact e)
    exact (D.mate_arm hs).no_private h (eq.symm ▸ D.private_user v') (D.user_open v')
  exact mem_union_left _ (mem_filter.mpr ⟨hp,D.label v',D.label v,D.mate v,v'.val,
    rfl,D.reads v,si,D.raw v',h,y,receives v'⟩)

end Fan


end QGCT.Quantum.Basin
