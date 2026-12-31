module

public import QGCT.Quantum.TripodSource

/-!
# At most three local charges can claim a given gate

A claim outside the private configuration must identify the terminal from a single input slot. The two slots allow at most two such claims, in addition to one claim from membership in the configuration itself.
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

def Pointer (A : Finset (Gain C (arcInputs m))) (y g : Fin C.size) :
    Wire (m*m) C.size → Prop
  | .gate r => r = y ∨ r ∈ reserved A ∧ Feeds C y r
  | .input i => Reads C i g ∧ ∃ r, r ≠ g ∧ Arm A i r ∧ Feeds C y r

def Claim (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y g : Fin C.size) :=
  Core A k t y g ∨ ∃ w ∈ args C g, Pointer A y g w

lemma one_parent (ei : Reads C i r) (ey : Feeds C y r) (ez : Feeds C z r) : y = z := by
  rcases other ei ey (by intro h;contradiction) ez with h|h
  · contradiction
  exact (Wire.gate.inj h).symm

lemma not_reserved (hy : y ∈ terminals A k t) : y ∉ reserved A :=
  outside (layer_sub (in_layer hy))

include f in
lemma pointer_unique (hy : y ∈ terminals A k t) (hz : z ∈ terminals A k t)
    (a : Pointer A y g w) (b : Pointer A z g w) : y = z := by
  cases w with
  | gate r =>
    rw [Pointer] at a b
    rcases a with rfl|⟨hr,er⟩ <;> rcases b with he|⟨hs,es⟩
    · exact he
    · exact (not_reserved hy hs).elim
    · exact (not_reserved hz (he ▸ hr)).elim
    obtain ⟨i,u⟩ := Reclaim.arm f hr
    exact one_parent u.reads er es
  | input i =>
    rw [Pointer] at a b
    obtain ⟨eg,r,nr,ar,er⟩ := a
    obtain ⟨_,s,ns,as',es⟩ := b
    obtain rfl := (ar.pair eg nr as'.reads).resolve_right ns
    exact one_parent ar.reads er es

include f hc ht in
theorem multiplicity {S : Finset (Fin C.size)} (hs : S ⊆ terminals A k t)
    (hp : ∀ y ∈ S, Claim A k t y g) : S.card ≤ 3 := by
  let K := S.filter fun y => Core A k t y g
  have hk : K.card ≤ 1 := by
    refine card_le_one.mpr fun y hy z hz =>
      core_unique f hc ht (hs (mem_filter.mp hy).1) (hs (mem_filter.mp hz).1)
        (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have hh (y) (hy : y ∈ S \ K) : ∃ w ∈ args C g, Pointer A y g w := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hy
    exact (hp y h).resolve_left fun e => h' (mem_filter.mpr ⟨h,e⟩)
  have hu : (S \ K).card ≤ (args C g).card := by
    by_cases ne : (S \ K).Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp ne]
    let : Nonempty (Wire (m*m) C.size) := ⟨.gate g⟩
    choose! v hv he using hh
    apply card_le_card_of_injOn v hv
    intro y hy z hz eq
    exact pointer_unique f (hs (mem_sdiff.mp hy).1) (hs (mem_sdiff.mp hz).1)
      (he y hy) (eq.symm ▸ he z hz)
  have := card_args C g
  have : (S \ K).card+K.card = S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

end QGCT.Quantum.Tripod
