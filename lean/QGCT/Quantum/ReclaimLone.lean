module

public import QGCT.Quantum.ReclaimRefund

/-!
# At most one uncompensated single incidence per entering wire
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Reclaim

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Ports
open QGCT.Quantum.Promised (omitted Tags)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {i j l : Fin (m*m)}
  {g h r s : Fin C.size} {w : Wire (m*m) C.size}

namespace Lone

variable (a : Lone A i g)
include a

lemma another (hm : 30 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (f : Frame A)
    (ne : i ≠ j) (ej : Reads C j g) :
    ∃ r, r ≠ g ∧ Reads C i r := by
  by_contra! hn
  have hr : Resilient (directedHamiltonian m) (arcInputs m) 1 :=
    hamiltonian_resilient (by omega)
  obtain ⟨x,y,hx,hy,hf⟩ := hr i (info a.1).1 {j} (by simp [ne]) (by simp) (fun _ => bit C g)
  have hb := (a.safe.gate a.entry.2).binary
  have hh : x j = bit C g := hx _ (mem_singleton_self _)
  have ho : C.outputs 0 ≠ .input i := by
    intro he
    obtain ⟨_,_,hv,_⟩ := f.normal.shift g hb.pos false
    have hne := hv.output
    rw [he] at hne
    exact hne (hv.inputs i)
  apply hf
  have ht : C.eval interpretation x 0 = C.eval interpretation y 0 := by
    refine C.program.wire_induction (P:=fun w => w ≠ .input i →
        traceAt C x w = traceAt C y w)
      (fun t e => hy t (fun h => e (congrArg _ h))) ?_ _ ho
    intro t ih _
    by_cases et : t = g
    · subst t
      rw [trace_gate,trace_gate,hb.force ej _ hh,hb.force ej _ ((hy j ne.symm).symm.trans hh)]
    rw [trace_gate,trace_gate]
    unfold Surplus.read
    exact congrArg _ (funext fun d => ih d (fun he =>
      hn _ et (mem_image.mpr ⟨d,mem_univ _,he⟩)))
  rwa [hc,hc,single_apply,single_apply] at ht

lemma unique (hm : 30 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (f : Rigid A)
    (d : Lone A j g) : i = j := by
  by_contra ne
  obtain ⟨r,hr,er⟩ := a.another hm hc f.toFrame ne d.entry.2
  have ar := a.arm er hr f.toFrame
  have alone (l) (el : Reads C l r) : i = l := by
    by_contra h
    have eq := ar.same_partner hc (hamiltonian_resilient (by omega)) h ne
      el a.entry.2 d.entry.2 hr
    subst l
    exact Arm.different f ar (d.arm el hr f.toFrame) ne a.entry.2 d.entry.2 hr
  apply a.2.1
  refine mem_refund.mpr ⟨a.1,r,ar,?_,Or.inr alone⟩
  intro hh
  obtain ⟨l,hl,el⟩ := mem_first.mp hh
  exact (info a.1).2.1 ((alone l el).symm ▸ hl)

end Lone

open Classical in
def narrow (A : Finset (Gain C (arcInputs m))) :=
  (externalWires A).filter (fun w => ∀ i, Wire.input i ∉ parents C w)

lemma narrow_sub (A : Finset (Gain C (arcInputs m))) : narrow A ⊆ incoming A := by
  classical
  exact (filter_subset _ _).trans (subset_union_left.trans subset_union_left)

lemma narrow_of_two {X : Finset (Fin C.size)}
    (hh : Wire.gate h ∈ externalWires A) (ht : 1 < (slots C X h).card) :
    Wire.gate h ∈ narrow A := by
  classical
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp ht
  have ea := (mem_filter.mp ha).2
  have eb := (mem_filter.mp hb).2
  refine mem_filter.mpr ⟨hh,fun i hi => ?_⟩
  rcases other ea eb (fun h => ne (Wire.gate.inj h)) hi with he|he <;> contradiction

end QGCT.Quantum.Reclaim
