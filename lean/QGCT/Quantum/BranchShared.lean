module

public import QGCT.Quantum.BranchCluster

/-!
# Turning a second input of a shared gate into a singleton
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x z : BitString n} {g h q u : Fin C.size}
    {p : Wire n C.size} {b : Bool} {Y : Finset (Fin C.size)} {e : ℕ} {f : Form (Wire n C.size)}
    {r s : Fin C.size}

open scoped Classical

theorem Rules.share (a : D.Rules P X Y) (ht : D.SwapTest k)
    (hi : i ∈ D.selected k X Y) (hj : j ∈ D.selected k X Y) (hn : i ≠ j)
    (hr : D.Twins i g r) (hs : D.Twins j g s) :
    ∃ h z, D.Cluster k P {i} {j} {g,r,h} {s} z ∧ Disjoint Y ({g,r,h} ∪ {s}) := by
  have nrs := a.not_parallel ht hi hj hn hr hs
  have hg := (safe_reader hi hr.first).clear
  have hu := (safe_reader hi hr.second).clear
  have hv := (safe_reader hj hs.second).clear
  obtain ⟨b,hb⟩ := a.two hg.mass hr.first hs.first (fun e => hn (Wire.input.inj e.symm))
  obtain ⟨h,hh⟩ := a.exit hg
  have hm := ((safe_reader hi hr.first).step hh).clear
  have n₁ := (exit_lt hh).ne
  have n₂ := ne_of_mem_of_not_mem hh (a.separate hi hr.first hr.second)
  have n₃ := ne_of_mem_of_not_mem hh (a.separate hj hs.first hs.second)
  obtain ⟨p,hp⟩ := a.other hj hs hb.swap
  have hC : ({g,r,h} : Finset _).card = 3 := by simp [hr.ne,n₁,n₂.symm]
  refine ⟨h,fun _ => b,⟨singleton_subset_iff.mpr (active_selected hi),?_,by simp [hn],
    by simp [hs.ne.symm,nrs.symm,n₃.symm],
    insert_subset hg.mass (insert_subset hu.mass (singleton_subset_iff.mpr hm.mass)),
    by simp,by simp [hC],by simp,?_⟩,?_⟩
  · intro u u'
    obtain rfl := mem_singleton.mp u'
    refine ⟨active_selected hj,affordable hj,s,mem_singleton_self _,⟨_,_,hp⟩,?_,
      fun _ h _ => mem_singleton.mp h⟩
    rw [a.twins hj hs]
    exact insert_subset (by simp) (by simp)
  · intro q hq
    have fx := hb.force a (D.raw P b (mem_singleton_self i))
    have ht : ∃ f : Form (Wire n C.size), Light f ∧ f.deps ⊆ (D.form q).deps ∧
        D.Holds P {i} b 12 (fun x => f.eval (traceAt C x) = sig C q x) ∧
        Wire.input j ∉ f.deps := by
      by_cases heq : q = g
      · subst q
        exact ⟨_,Light.fixed b,empty_subset _,((Holds.weaken fx (by decide)).map
          fun _ h => h.symm),notMem_empty _⟩
      have he : q = r ∨ q = h := by
        simpa [heq] using hq
      have hsav : D.Saved P {i} b q := by
        rcases he with rfl|rfl
        · exact a.collapse hu.mass hr.second (D.raw P b (mem_singleton_self i)) (by decide)
        exact a.collapse hm.mass hh fx (by decide)
      obtain ⟨f,hf,hd,hv⟩ := hsav
      refine ⟨f,hf,hd,hv,?_⟩
      intro e
      have hl : q ∈ D.live := by
        rcases he with rfl|rfl
        · exact D.mass_live hu.mass
        exact D.mass_live hm.mass
      have hf : q ∈ D.readers (.input j) := mem_filter.mpr ⟨hl,hd e⟩
      rw [a.twins hj hs] at hf
      have eq := mem_singleton.mp ((mem_insert.mp hf).resolve_left heq)
      exact (he).elim (fun h => nrs (h.symm.trans eq))
        (fun h => n₃ (h.symm.trans eq))
    obtain ⟨f,hf,hd,⟨R,hR,hr,hv⟩,hn⟩ := ht
    refine ⟨R,{i},f,⟨hR,hr,le_rfl,by simp,hf.ordinary,fun _ => hf,?_,hv⟩,hd,?_⟩
    · intro p hp
      have pr := D.prior _ _ (hd hp)
      exact ⟨pr.1,pr.2,notMem_empty _,q,hq,hd hp⟩
    exact fun _ h => mem_singleton.mp h ▸ hn
  simp [disjoint_insert_right,hg.free,hu.free,hm.free,hv.free]

end QGCT.Quantum.Residual.Frame
