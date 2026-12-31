module

public import QGCT.Quantum.BasinCount

/-!
# The source configuration of each exceptional block

Each gate is internal to at most one exceptional configuration. The
other ways to use it identify a unique root via one operand.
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

open QGCT.Quantum.Tripod (Pointer)

def Leaf (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y g : Fin C.size) :=
  g ∈ directSet A ∧ ∃ h, h ∈ block A k t y ∧ Feeds C g h

def Owner (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y : Fin C.size) (i : Fin (m*m)) :=
  i ∈ selected A ∧ ∃ g, Leaf A k t y g ∧ Reads C i g

def Core (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y g : Fin C.size) :=
  g ∈ block A k t y ∨ ∃ i, Owner A k t y i ∧ Reads C i g


lemma Leaf.early (h : Leaf A k t y g) (hy : y ∈ terminals A k t) : g < y := by
  obtain ⟨_,r,e,er⟩ := h
  exact (before er).trans_le (latest hy e)

include f hc ht in
lemma owner_unique (hy : y ∈ terminals A k t) (hz : z ∈ terminals A k t)
    (a : Owner A k t y i) (b : Owner A k t z i) : y = z := by
  obtain ⟨si,g,⟨_,h,hh,eh⟩,eg⟩ := a
  obtain ⟨_,r,⟨_,p,hp,ep⟩,er⟩ := b
  obtain rfl := Tripod.inner_unique f hc ht si eg er eh ep (in_layer hh) (in_layer hp)
  obtain rfl := f.seed_sole (retained si) eg ep _ eh
  exact unique (top hy) (top hz) hh hp

include f hc ht in
theorem core_unique (hy : y ∈ terminals A k t) (hz : z ∈ terminals A k t)
    (a : Core A k t y g) (b : Core A k t z g) : y = z := by
  rcases a with a|⟨i,a,ei⟩ <;> rcases b with b|⟨j,b,ej⟩
  · exact unique (top hy) (top hz) a b
  · exact (not_reserved a (mem_union_left _ (mem_first.mpr ⟨j,b.1,ej⟩))).elim
  · exact (not_reserved b (mem_union_left _ (mem_first.mpr ⟨i,a.1,ei⟩))).elim
  obtain rfl := (independent f).distinct _ a.1 _ b.1 _ ei ej
  exact owner_unique f hc ht hy hz a b

def Claim (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y g : Fin C.size) :=
  Core A k t y g ∨ ∃ w ∈ args C g, Pointer A y g w

include f in
lemma pointer_unique (hy : y ∈ terminals A k t) (hz : z ∈ terminals A k t)
    (a : Pointer A y g w) (b : Pointer A z g w) : y = z := by
  cases w with
  | gate r =>
    rw [Pointer] at a b
    rcases a with rfl|⟨hr,er⟩ <;> rcases b with he|⟨hs,es⟩
    · exact he
    · exact (not_reserved (in_block hy) hs).elim
    · exact (not_reserved (in_block hz) (he ▸ hr)).elim
    obtain ⟨i,u⟩ := Reclaim.arm f hr
    exact Tripod.one_parent u.reads er es
  | input i =>
    rw [Pointer] at a b
    obtain ⟨eg,r,nr,ar,er⟩ := a
    obtain ⟨_,s,ns,as',es⟩ := b
    obtain rfl := (ar.pair eg nr as'.reads).resolve_right ns
    exact Tripod.one_parent ar.reads er es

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


end QGCT.Quantum.Basin
