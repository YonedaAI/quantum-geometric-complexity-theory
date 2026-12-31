module

public import QGCT.Quantum.CrestMint

/-!
# A fresh operand gives another saving
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {x : BitString n} {g h u v : Fin C.size} {p w : Wire n C.size}
    {b c : Bool} {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {d e : ℕ}
    {f : Form (Wire n C.size)} {β : Fin n}

open scoped Classical

lemma Promise.of_holds (hg : g ∈ D.mass)
    (hf : Light f) (hd : f.deps ⊆ (D.form g).deps) (ht : T.card ≤ 6)
    (he : D.Holds P T b d (fun x => traceAt C x p = !b →
      f.eval (traceAt C x) = sig C g x)) (h : d ≤ 32) :
    D.Promise P T (fun _ => b) b p g := by
  obtain ⟨R,hr,hc,hv⟩ := he.weaken h
  exact ⟨hg,_,hf,hd,R,hr,hc,T,le_rfl,ht,hv⟩

lemma Promise.gate (hg : g ∈ D.mass) (ht : T.card ≤ 6)
    (he : D.Holds P T b 28 (fun x => traceAt C x p = traceAt C x (.gate g))) :
    D.Promise P T (fun _ => b) b p g :=
  of_holds hg (.fixed (!b)) (empty_subset _) ht
    (he.map fun _ u h => h.symm.trans u) (by decide)

lemma Rules.bonus (a : D.Rules P X Y) (hg : g ∈ D.mass)
    (hr : g ∈ D.readers w) (ht : T.card ≤ 6)
    (he : D.Holds P T b 28 (fun x => traceAt C x p = traceAt C x w)) :
    D.Promise P T (fun _ => b) b p g := by
  have h := he.map (β:=fun x => traceAt C x p = !b → traceAt C x w = !b)
    (fun _ e h => e.symm.trans h)
  rcases a.branch hg hr with hf|⟨c,v,hf⟩
  · refine Promise.of_holds hg (.fixed b) (empty_subset _) ht
      ((h.join (a.equation (D.mass_live hg) T b)).map ?_) (by decide)
    intro x hx e
    rw [hx.2,hf]
    change b = (!traceAt C x w)
    rw [hx.1 e,Bool.not_not]
  by_cases hc : (!b) = c
  · refine Promise.of_holds hg (.fixed c) (empty_subset _) ht
      ((h.join (hf.value a T b)).map ?_) (by decide)
    intro x hx e
    rw [hx.2,hx.1 e,hc,merge_forces]
    rfl
  have hn : (!b) = !c := Bool.eq_not_of_ne hc
  refine Promise.of_holds hg (.relay v) (singleton_subset_iff.mpr
    (mem_filter.mp hf.right).2) ht ((h.join (hf.value a T b)).map ?_) (by decide)
  intro x hx e
  rw [hx.2,hx.1 e,hn,merge_passes]
  rfl

end QGCT.Quantum.Residual.Frame
