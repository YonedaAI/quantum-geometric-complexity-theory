module

public import QGCT.Quantum.ReclaimRatio

/-!
# A sensitive flip has to pass through two consecutive gates

The argument follows differing gates backwards. It allows every side
wire, including an alternate route carrying the same raw bit.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Pivotal


open QGCT.BooleanSemantics

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j l : Fin n} {g h r s d t : Fin C.size}
  {x y : BitString n}

def Changes (C : Circuit signature n 1) (x y : BitString n) (g : Fin C.size) :=
  traceAt C x (.gate g) ≠ traceAt C y (.gate g)

lemma path (f : Frame A) {b : BooleanFunction n} (hc : C.Computes interpretation (single b))
    (hr : ∃ g, Reads C i g) (ho : ∀ g, Reads C i g → OpenGate A g)
    (hy : ∀ j, j ≠ i → x j = y j) (hb : b x ≠ b y) :
    ∃ g t, Reads C i g ∧ Feeds C g t ∧ Changes C x y g ∧ Changes C x y t := by
  obtain ⟨g,eg⟩ := hr
  have hn : C.outputs 0 ≠ .input i := by
    intro he
    obtain ⟨_,_,hv,_⟩ := f.normal.shift g (ho _ eg).binary.pos false
    have hne := hv.output
    rw [he] at hne
    exact hne (hv.inputs i)
  by_contra! h
  apply hb
  have ht : C.eval interpretation x 0 = C.eval interpretation y 0 := by
    refine C.program.wire_induction (P:=fun w => w ≠ .input i →
        (∀ d, w = .gate d → ¬ Reads C i d) → traceAt C x w = traceAt C y w)
      (fun j e _ => hy j (fun he => e (congrArg _ he))) ?_ _ hn
      (fun d he hd => (ho _ hd).out he)
    intro t ih _ et
    by_cases ne : Changes C x y t
    · rw [trace_gate,trace_gate]
      unfold Surplus.read
      apply congrArg
      funext a
      let w := ((C.program.lines t).wires a)
      by_cases hu : ∃ u, w = .gate u ∧ Reads C i u
      · obtain ⟨u,eu,er⟩ := hu
        have hf : Feeds C u t := mem_image.mpr ⟨a,mem_univ _,eu⟩
        have eq : ¬ Changes C x y u := fun he => h _ _ er hf he ne
        change traceAt C x w = traceAt C y w
        rw [eu]
        exact not_not.mp eq
      exact ih a (fun e => et _ rfl (mem_image.mpr ⟨a,mem_univ _,e⟩)) (fun d he hd => hu ⟨d,he,hd⟩)
    exact not_not.mp ne
  rwa [hc,hc,single_apply,single_apply] at ht

lemma unchanged (hb : Binary C g) {w : Wire n C.size} (hw : w ∈ args C g)
    (hx : traceAt C x w = bit C g) (hy : traceAt C y w = bit C g) :
    ¬ Changes C x y g := by
  intro h
  apply h
  rw [trace_gate,trace_gate,hb.force hw _ hx,hb.force hw _ hy]

end QGCT.Quantum.Pivotal
