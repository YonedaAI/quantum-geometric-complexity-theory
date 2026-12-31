module

public import QGCT.Quantum.TripodFanout

/-!
# The case of at most one outside user

Among the at most four users, all except possibly one read a selected label whose other reader lies in the three-leaf configuration. Their raw arguments are distinct and distributivity separates their successors.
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

/-- Each user of the terminal has one raw argument with a second reader
and a unique successor. -/
structure Fan (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y : Fin C.size) where
  shape : Shape A k t y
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
  obtain ⟨R⟩ := shape hy
  choose i hi using fun v : ↥(users C y) =>
    Reclaim.arm f (reserved_user hy (mem_users.mp v.property))
  choose r nr hr using fun v => (hi v).another
  choose s es using fun v => ((hi v).open1 (hi v).reads).next f.normal
  exact ⟨⟨R,hn,i,r,s,hi,nr,hr,es⟩⟩

namespace Fan

variable (D : Fan A k t y) {v v' : ↥(users C y)}

include D in
lemma mem : y ∈ terminals A k t := D.shape.mem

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
  have ne : r ≠ v.val := fun e => er.early.not_ge ((before (receives v)).le.trans_eq e.symm)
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
  exact (D.inner_mate h).early.not_ge ((before (receives v')).le.trans_eq he)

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

end QGCT.Quantum.Tripod
