module

public import QGCT.Quantum.PinCutSpare

/-!
# Pinning all marked stems with one selected partner

Every omitted stem with a reader in the direct set has a private second reader. The selected partners used to block the shared readers are distinct, so the single global assignment required for collision concentration exists.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.PinCut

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

def handled (A : Finset (Gain C (arcInputs m))) :=
  (omitted A).filter fun i => Stem A i ∧ i ∉ duplicate A

lemma shared (e : i ∈ handled A) : ∃ j ∈ selected A, ∃ g, Reads C i g ∧ Reads C j g := by
  obtain ⟨hi,si,ni⟩ := mem_filter.mp e
  by_contra! hn
  refine ni (Pivotal.mem_duplicate.mpr ⟨hi,si,?_⟩)
  intro g eg ng
  obtain ⟨j,hj,ej⟩ := mem_first.mp ng
  exact hn j hj g eg ej

include f hm hc in
theorem pinned :
    ∃ D : Family C (handled A), ∀ i g, Reads C i.val g → g ∉ directSet A → g = D.reader i := by
  have hA : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4*3) (Nat.mul_le_mul (by omega) (by omega))
  have hout := Unbranched.output_gate hc (hamiltonian_resilient (by omega)) hA
  let X := handled A
  have hi (i : ↥X) : i.val ∈ omitted A := (mem_filter.mp i.property).1
  have si (i : ↥X) : Stem A i.val := (mem_filter.mp i.property).2.1
  choose u hu d ed eu using fun i : ↥X => shared i.property
  have nd (i : ↥X) : d i ∈ directSet A := mem_first.mpr ⟨_,hu i,eu i⟩
  have ni (i : ↥X) : i.val ≠ u i := (ne_of_mem_of_not_mem (hu i) (info (hi i)).2.1).symm
  have hnd (i : ↥X) : Shared C (u i) i.val := ⟨(ni i).symm,_,eu i,ed i⟩
  have inj : Function.Injective u := fun i j e =>
    Subtype.ext (one_neighbor hc (hamiltonian_resilient (by omega)) f.toFrame
      (retained (hu i)) (hnd i) (e.symm ▸ hnd j))
  let z := Function.extend u (fun i => bit C (d i)) (fun _ => false)
  choose p ap np using fun i : ↥X => extra_stem hc (hamiltonian_resilient (by omega))
    f (si i) (info (hi i)).2.1
  have ep (i : ↥X) : Eligible A i.val (p i) := ⟨ap i,np i,Or.inl (si i)⟩
  have ip : Function.Injective p := fun i j e =>
    Subtype.ext (Reclaim.unique hm hc (hi i) (hi j) (ep i) (e.symm ▸ ep j))
  have ne (i : ↥X) : p i ≠ d i := (ne_of_mem_of_not_mem (nd i) (np i)).symm
  choose g eg using fun i : ↥X => ((ap i).open1 (ap i).reads).next f.normal
  have route (i : ↥X) : Link C i.val (u i) (z (u i)) (p i) (g i) := by
    refine ⟨ni i,(ap i).reads,eg i,(ap i).unique (eg i),((ap i).open1 (ap i).reads).out,?_⟩
    intro r er nr x y hx hy
    obtain rfl := ((ap i).pair (ed i) (ne i) er).resolve_left nr
    have hb := ((ap i).open1 (ed i)).binary
    have hz : z (u i) = bit C (d i) := inj.extend_apply _ _ _
    rw [sig,sig,trace_gate,trace_gate,hb.force (eu i) _ (hx.trans hz),hb.force (eu i) _ (hy.trans hz)]
  refine ⟨⟨fun _ h => (info (mem_filter.mp h).1).1,u,fun i h =>
    (info (mem_filter.mp h).1).2.1 (hu i),z,p,g,route,ip,hout⟩,?_⟩
  intro i r er nr
  exact ((ap i).pair (ed i) (ne i) er).resolve_right (fun e => nr (e.symm ▸ nd i))

def PrivateMark (A : Finset (Gain C (arcInputs m))) (i : Fin (m*m)) (g : Fin C.size) :=
  i ∈ handled A ∧ ∃ p, Reads C i p ∧ p ∉ directSet A ∧ Feeds C p g

def clashes (A : Finset (Gain C (arcInputs m))) :=
  univ.filter fun g => ∃ i j, i ≠ j ∧ PrivateMark A i g ∧ PrivateMark A j g

include f hc in
theorem clashes_count (hm : 42 ≤ m) : (clashes A).card ≤ 8*m := by
  obtain ⟨D,hp⟩ := pinned f (by omega) hc
  have eq {g : Fin C.size} (i) (h : PrivateMark A i g) : ∃ a, a.val = i ∧ D.toGate a = g := by
    obtain ⟨hi,p,ep,np,eg⟩ := h
    let a : ↥(handled A) := ⟨i,hi⟩
    rw [hp a p ep np] at eg
    exact ⟨a,rfl,((D.route a).sole _ eg).symm⟩
  have hs : clashes A ⊆ D.collisions.image D.toGate := by
    intro r hr
    obtain ⟨i,j,ne,ei,ej⟩ := (mem_filter.mp hr).2
    obtain ⟨a,rfl,ha⟩ := eq _ ei
    obtain ⟨b,rfl,hb⟩ := eq _ ej
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,b,fun h => ne (congrArg _ h),
      ha.trans hb.symm⟩,ha⟩
  exact (card_le_card hs).trans (card_image_le.trans (D.count hm hc))

end QGCT.Quantum.PinCut
