module

public import QGCT.Quantum.TripodStructure

/-!
# Ownership of the three direct readers leading to a terminal

A selected label has at most one reader sending its signal into an inner gate. An inner double merge also has a unique successor. Hence neither of the two local readers of any terminal label, nor either binary gate combining the three incoming readings, can belong to a second terminal in this way.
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

def Base (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y g : Fin C.size) :=
  g = y ∨ (g ∈ doubles A k t ∧ Feeds C g y)

def Leaf (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y g : Fin C.size) :=
  g ∈ directSet A ∧ ∃ h, Base A k t y h ∧ Feeds C g h

def Owner (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y : Fin C.size) (i : Fin (m*m)) :=
  i ∈ selected A ∧ ∃ g, Leaf A k t y g ∧ Reads C i g

def Core (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y g : Fin C.size) :=
  Base A k t y g ∨ ∃ i, Owner A k t y i ∧ Reads C i g

lemma in_layer (hy : y ∈ terminals A k t) : y ∈ Escape.layer A k t :=
  (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hy).1).1).1

lemma open_layer (hh : h ∈ Escape.layer A k t) : OpenGate A h := by
  have e := layer_step.mp (layer_mono hh)
  exact ⟨e.2.1,e.2.2.1,(mem_sdiff.mp (mem_sdiff.mp e.1).1).2⟩

lemma Base.inside (hy : y ∈ terminals A k t) (he : Base A k t y h) : h ∈ Escape.layer A k t :=
  he.elim (fun e => e.symm ▸ in_layer hy) fun h => (mem_filter.mp h.1).1

lemma Base.out (hy : y ∈ terminals A k t) (he : Base A k t y h) : h ∉ reserved A :=
  outside (layer_sub (he.inside hy))

lemma Leaf.early (h : Leaf A k t y g) : g < y := by
  obtain ⟨_,r,e,er⟩ := h
  exact (before er).trans_le (e.elim (fun e => e.le) (fun e => (before e.2).le))

include f in
lemma safe_layer (hh : h ∈ Escape.layer A k t) : Safe A 1 (.gate h) := by
  intro r er
  by_cases he : r ∈ reserved A
  · exact ⟨Reclaim.clear f he,trivial⟩
  exact ⟨open_layer (stays hh er he),trivial⟩

include f in
lemma double_unique (hh : h ∈ doubles A k t) (e : Feeds C h y) : Sole C h y := by
  obtain ⟨g,hg,s,hs,ne⟩ := one_lt_card.mp (mem_filter.mp hh).2
  obtain ⟨dg,eg⟩ := mem_filter.mp hg
  obtain ⟨ds,es⟩ := mem_filter.mp hs
  obtain ⟨i,hi,ei⟩ := mem_first.mp dg
  obtain ⟨j,hj,ej⟩ := mem_first.mp ds
  have u : CoreMerge A i j g s h :=
    ⟨f.toFrame,retained hi,retained hj,ei,ej,ne,eg,es,safe_layer f (mem_filter.mp hh).1,
      (independent f).distinct i hi j hj⟩
  exact u.unique e

include f in
lemma base_unique (hy : y ∈ terminals A k t) (hz : z ∈ terminals A k t)
    (a : Base A k t y h) (b : Base A k t z h) : y = z := by
  rcases a with e|⟨ha,ea⟩
  · subst h
    exact b.resolve_right fun h => triple_not_double (mem_filter.mp hy).1 h.1
  rcases b with e|⟨_,eb⟩
  · subst h
    exact (triple_not_double (mem_filter.mp hz).1 ha).elim
  exact double_unique f ha eb y ea

include f hc ht in
lemma inner_unique (si : i ∈ selected A) (eg : Reads C i g) (er : Reads C i r)
    (eh : Feeds C g h) (hp : Feeds C r p)
    (hh : h ∈ Escape.layer A k t) (hP : p ∈ Escape.layer A k t) : g = r := by
  obtain ⟨s,es,q,hq,eq⟩ := survives f si hc ht
  by_contra ne
  rcases f.seed_double (retained si) eg er ne es with rfl|rfl
  · exact (mem_sdiff.mp hq).2 ((f.seed_sole (retained si) eg eq _ eh) ▸ hh)
  exact (mem_sdiff.mp hq).2 ((f.seed_sole (retained si) er eq _ hp) ▸ hP)

include f hc ht in
lemma owner_unique (hy : y ∈ terminals A k t) (hz : z ∈ terminals A k t)
    (a : Owner A k t y i) (b : Owner A k t z i) : y = z := by
  obtain ⟨si,g,⟨_,h,hh,eh⟩,eg⟩ := a
  obtain ⟨_,r,⟨_,p,hp,ep⟩,er⟩ := b
  obtain rfl := inner_unique f hc ht si eg er eh ep (hh.inside hy) (hp.inside hz)
  obtain rfl := f.seed_sole (retained si) eg ep _ eh
  exact base_unique f hy hz hh hp

include f hc ht in
theorem core_unique (hy : y ∈ terminals A k t) (hz : z ∈ terminals A k t)
    (a : Core A k t y g) (b : Core A k t z g) : y = z := by
  rcases a with a|⟨i,a,ei⟩ <;> rcases b with b|⟨j,b,ej⟩
  · exact base_unique f hy hz a b
  · exact (a.out hy (mem_union_left _ (mem_first.mpr ⟨j,b.1,ej⟩))).elim
  · exact (b.out hz (mem_union_left _ (mem_first.mpr ⟨i,a.1,ei⟩))).elim
  obtain rfl := (independent f).distinct _ a.1 _ b.1 _ ei ej
  exact owner_unique f hc ht hy hz a b

end QGCT.Quantum.Tripod
