module

public import QGCT.Quantum.ReclaimArm
public import QGCT.Quantum.PromisedRatio

/-!
# The two readers cannot be shared twice
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Reclaim

variable {n : ℕ} {C : Circuit signature n 1} {E X : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j l : Fin n} {g h k r s t : Fin C.size} {b : Bool}

open QGCT.Quantum.Frontier QGCT.Quantum.Ports

namespace Arm

lemma different (f : Rigid A) (a : Arm A i g) (d : Arm A j g)
    (hij : i ≠ j) (er : Reads C i r) (ds : Reads C j r) (hr : g ≠ r) : False := by
  have eg := a.reads
  have dg := d.reads
  obtain ⟨x,y,he,hx,hy,ho⟩ := f.separate _ a.mem _ d.mem hij
  have eq (k) (ei : Reads C i k) (ej : Reads C j k) :
      traceAt C x (.gate k) = traceAt C y (.gate k) := by
    have p := (a.open1 ei).binary.both ei ej (fun h => hij (Wire.input.inj h))
    rw [p.eval,p.eval,logic_comm]
    exact congrArg₂ _ hy hx
  have out (u : Fin n) : C.outputs 0 ≠ .input u := by
    intro e
    obtain ⟨v,_,hv,_⟩ := f.normal.shift g (a.open1 eg).binary.pos false
    have hne := hv.output
    rw [e] at hne
    exact hne (hv.inputs u)
  apply ho
  refine C.program.wire_induction (P:=fun w => w ≠ .input i → w ≠ .input j →
      traceAt C x w = traceAt C y w)
    (fun t hti htj => he t (fun e => hti (congrArg _ e)) (fun e => htj (congrArg _ e)))
    ?_ _ (out _) (out _)
  intro k ih _ _
  by_cases ek : k = g
  · subst k;exact eq g eg dg
  by_cases ek' : k = r
  · subst k;exact eq r er ds
  rw [traceAt,traceAt,C.program.trace_gate,C.program.trace_gate]
  apply congrArg
  funext z
  apply ih
  · intro e
    exact ek' ((a.pair er hr (mem_image.mpr ⟨_,mem_univ z,e⟩)).resolve_left ek)
  intro e
  exact ek' ((d.pair ds hr (mem_image.mpr ⟨_,mem_univ z,e⟩)).resolve_left ek)


lemma same_partner {f : BooleanFunction n} (hc : C.Computes interpretation (single f))
    (hr : Resilient f E 2) (a : Arm A i g)
    (ne : i ≠ j) (ne' : i ≠ l) (ej : Reads C j g)
    (er : Reads C i r) (el : Reads C l r) (h : g ≠ r) : j = l := by
  by_contra hn
  have eg := a.reads
  have og := a.open1 eg
  let z (t : Fin n) := if t=j then bit C g else bit C r
  obtain ⟨x,y,hx,hy,hf⟩ := hr i a.mem {j,l} (by simp [ne,ne']) (by simp [hn]) z
  have fixed (t w) (et : Reads C i t) (ew : Reads C w t) (hw : w ∈ ({j,l} : Finset _))
      (hne : w ≠ i) (hv : z w = bit C t) :
      traceAt C x (.gate t) = traceAt C y (.gate t) := by
    have hb := (a.open1 et).binary
    have h₁ := (hx _ hw).trans hv
    rw [trace_gate,trace_gate,hb.force ew _ h₁,hb.force ew _ ((hy w hne).symm.trans h₁)]
  have ho : C.outputs 0 ≠ .input i := by
    intro he
    obtain ⟨_,_,hv,_⟩ := a.normal.shift g og.binary.pos false
    have hne := hv.output
    rw [he] at hne
    exact hne (hv.inputs i)
  apply hf
  have ht : C.eval interpretation x 0 = C.eval interpretation y 0 := by
    refine C.program.wire_induction (P:=fun w => w ≠ .input i →
        traceAt C x w = traceAt C y w)
      (fun t e => hy t (fun h => e (congrArg _ h))) ?_ _ ho
    intro t ih _
    by_cases et : Reads C i t
    · rcases a.pair er h et with rfl | rfl
      · exact fixed _ _ eg ej (by simp) ne.symm (by simp [z])
      exact fixed _ _ er el (by simp) ne'.symm (by simp [z,Ne.symm hn])
    rw [trace_gate,trace_gate]
    unfold Surplus.read
    exact congrArg _ (funext fun d => ih d (fun he =>
      et (mem_image.mpr ⟨d,mem_univ _,he⟩)))
  rwa [hc,hc,single_apply,single_apply] at ht

end Arm

lemma extra_stem {f : BooleanFunction n} (hc : C.Computes interpretation (single f))
    (hr : Resilient f E 2) (a : Rigid A) (u : Stem A i) (hi : i ∉ selected A) :
    ∃ g, Arm A i g ∧ g ∉ first C (selected A) := by
  obtain ⟨g,r,ne,eg,er⟩ := u.pair
  have ag := Arm.of_stem a.toFrame u eg
  by_cases h : g ∈ first C (selected A)
  · refine ⟨r,Arm.of_stem a.toFrame u er,?_⟩
    intro h'
    obtain ⟨j,hj,dg⟩ := mem_first.mp h
    obtain ⟨l,hl,dl⟩ := mem_first.mp h'
    have hij := ne_of_mem_of_not_mem hj hi
    have hil := ne_of_mem_of_not_mem hl hi
    have hh := ag.same_partner hc hr hij.symm hil.symm dg er dl ne
    subst l
    exact Arm.different a ag (Arm.of_stem a.toFrame (retained hj) dg) hij.symm er dl ne
  exact ⟨g,ag,h⟩

end QGCT.Quantum.Reclaim
