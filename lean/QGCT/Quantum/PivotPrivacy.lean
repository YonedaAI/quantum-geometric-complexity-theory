module

public import QGCT.Quantum.DirectedTriples
import Mathlib.Logic.Function.Basic

/-!
# A private reader or a repeated partner

If every reader of input i also reads another raw input and all these
partners are distinct, a simultaneous assignment to the partners can
force every reader. This contradicts resilience up to the number of
readers. Thus a bounded-degree variable has a private reader or shares
at least two gates with the same other input.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Triples

variable {n k : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {f : BooleanFunction n} {i j : Fin n} {g : Fin C.size}

def PrivateRead (C : Circuit signature n 1) (i : Fin n) (g : Fin C.size) : Prop :=
  Wire.input i ∈ args C g ∧ ∀ j, Wire.input j ∈ args C g → i = j

def joint (C : Circuit signature n 1) (i j : Fin n) :=
  readers C (.input i) ∩ readers C (.input j)

lemma mem_joint : g ∈ joint C i j ↔ Wire.input i ∈ args C g ∧ Wire.input j ∈ args C g := by
  simp [joint,readers]

lemma joint_comm (C : Circuit signature n 1) (i j : Fin n) :
    joint C i j = joint C j i := inter_comm _ _

lemma arg_unique {a b c : Wire n C.size} (ha : a ∈ args C g) (hb : b ∈ args C g)
    (hc : c ∈ args C g) (hba : b ≠ a) (hca : c ≠ a) : b = c := by
  have h : ((args C g).erase a).card ≤ 1 := by
    rw [card_erase_of_mem ha]
    have := card_args C g
    omega
  exact card_le_one.mp h _ (mem_erase.mpr ⟨hba,hb⟩) _ (mem_erase.mpr ⟨hca,hc⟩)

lemma private_of_gate {v : Fin C.size} (hi : Wire.input i ∈ args C g)
    (hv : Wire.gate v ∈ args C g) : PrivateRead C i g :=
  ⟨hi,fun j hj => Wire.input.inj (arg_unique hv hi hj (by simp) (by simp))⟩

theorem private_or_repeated (hc : C.Computes interpretation (single f)) (hf : Resilient f E k)
    (he : 1 < E.card) (hk : 1 ≤ k) (hi : i ∈ E) (hl : (readers C (.input i)).card ≤ k) :
    (∃ g, PrivateRead C i g) ∨ ∃ j, i ≠ j ∧ 1 < (joint C i j).card := by
  classical
  by_cases hp : ∃ g, PrivateRead C i g
  · exact Or.inl hp
  right
  let R := readers C (.input i)
  have hcomp (u : ↥R) : ∃ j, Wire.input j ∈ args C u.val ∧ i ≠ j := by
    by_contra! h
    exact hp ⟨u.val,(mem_filter.mp u.property).2,h⟩
  choose peer hpeer hne using hcomp
  by_contra! hsmall
  have hinj : Function.Injective peer := by
    intro a b hab
    have ha : a.val ∈ joint C i (peer b) :=
      mem_joint.mpr ⟨(mem_filter.mp a.property).2,hab ▸ hpeer a⟩
    have hb : b.val ∈ joint C i (peer b) :=
      mem_joint.mpr ⟨(mem_filter.mp b.property).2,hpeer b⟩
    exact Subtype.ext (card_le_one.mp (hsmall _ (hne b)) _ ha _ hb)
  choose bit mask using fun a => arg_forces (hpeer a)
  let S := univ.image peer
  have hiS : i ∉ S := by
    intro h
    obtain ⟨a,_,ha⟩ := mem_image.mp h
    exact hne a ha.symm
  have hS : S.card ≤ k := card_image_le.trans (by rw [card_univ,Fintype.card_coe]; exact hl)
  let z := Function.extend peer bit (fun _ => false)
  obtain ⟨x,y,hx,hxy,hdiff⟩ := hf i hi S hiS hS z
  have hfix (a : ↥R) : x (peer a) = bit a :=
    (hx _ (mem_image_of_mem _ (mem_univ a))).trans (hinj.extend_apply bit _ a)
  obtain ⟨g,hg⟩ := Unbranched.output_gate hc (hf.mono hk) he
  have heval : C.eval interpretation x 0 = C.eval interpretation y 0 := by
    refine Unbranched.unchanged_outside (U := {.input i}) (w := .input i)
      (Set.mem_singleton _) (fun _ hp => Or.inl hp) hxy ?_ (C.outputs 0) (by rw [hg]; simp)
    intro p hw
    let a : ↥R := ⟨p.1,mem_filter.mpr ⟨mem_univ _,hw ▸ slot_in (C := C) p⟩⟩
    exact mask a x y (hfix a) ((hxy _ (hne a).symm).symm.trans (hfix a))
  rw [hc,hc,single_apply,single_apply] at heval
  exact hdiff heval

end QGCT.Quantum.Triples
