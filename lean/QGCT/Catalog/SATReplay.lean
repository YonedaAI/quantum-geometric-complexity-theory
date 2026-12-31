module

public import QGCT.Catalog.SATEntry

/-!
# Transcript-preserving splicing

Two halting runs with identical output and identical crossing trace
determine a halting run on the splice with that very trace. The proof
follows one run for as long as the input head stays on its current
side, then resumes the other run at the matching arrival.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Trail

variable {x y z : List Bool} {a : Cfg k Bool Q x} {b' : Cfg k Bool Q y}
  {c : Cfg k Bool Q z} {u v : ℕ} {e : Bool}

variable {out : List Bool}

theorem replay (n : ℕ) (hn : u+v ≤ n)
    (hx : Face p e x z) (hy : Face p (!e) y z)
    (ha : side p a = e) (hb : side p b' = e) (hc : Align a c)
    (h₁ : Ends M a u out) (h₂ : Ends M b' v out)
    (he : trace M p a u = trace M p b' v) :
    ∃ w, Ends M c w out ∧ trace M p c w = trace M p a u := by
  induction n generalizing x y a b' c u v e with
  | zero =>
    have hu : u = 0 := by omega
    subst u
    exact ⟨0,h₁.zero hc,rfl⟩
  | succ n ih =>
    cases u with
    | zero => exact ⟨0,h₁.zero hc,rfl⟩
    | succ t =>
      have ht := hc.advance M hx ha
      have hj := hc.jump_eq M p ht
      suffices ∃ w, Ends M (M.step c) w out ∧ trace M p (M.step c) w = trace M p (M.step a) t by
        obtain ⟨w,hw,heq⟩ := this
        exact ⟨w+1,hw.back,by rw [trace,trace,hj,heq]⟩
      by_cases hm : side p a = side p (M.step a)
      · rw [trace,jump,ite_eq_left hm,List.nil_append] at he
        exact ih (by omega : t+v ≤ n) hx hy (hm.symm.trans ha) hb ht h₁.step h₂ he
      rw [trace,jump,ite_eq_right hm,List.singleton_append] at he
      obtain ⟨b,t',ht',hB,hb',hp',hs',he'⟩ := enter h₂ hb he.symm
      have ho := opposite ha hm
      have hz : Align b (M.step c) :=
        ⟨hs'.trans ht.1,hp'.trans (((reach hm).trans (congrArg (atCut p) ho)).symm.trans ht.2)⟩
      obtain ⟨w,hw,hu⟩ := ih (by omega : t'+t ≤ n) hy (by simpa using hx)
        hb' ho hz hB h₁.step he'
      exact ⟨w,hw,hu.trans he'⟩

theorem combine (hp : 1 ≤ p) (hx : Face p true x z) (hy : Face p false y z)
    (h₁ : Ends M (M.initCfg x) u out) (h₂ : Ends M (M.initCfg y) v out)
    (he : crossingSeq M x u p = crossingSeq M y v p) :
    ∃ w, Ends M (M.initCfg z) w out ∧ crossingSeq M z w p = crossingSeq M x u p := by
  have hs (x : List Bool) : side p (M.initCfg x) = true := by
    apply decide_eq_true
    change (1 : Fin (x.length+2)).val ≤ p
    simpa using hp
  have hc : Align (M.initCfg x) (M.initCfg z) := by
    refine ⟨rfl,?_⟩
    change (1 : Fin (x.length+2)).val = (1 : Fin (z.length+2)).val
    simp
  obtain ⟨w,hw,htr⟩ := replay (u+v) le_rfl hx hy (hs x) (hs y) hc h₁ h₂
    (by rw [trace_eq,trace_eq,he])
  rw [trace_eq,trace_eq] at htr
  exact ⟨w,hw,htr⟩

theorem rectangular (hp : 1 ≤ p) (hx : Face p true x z) (hy : Face p false y z)
    (h₁ : Ends M (M.initCfg x) u out) (h₂ : Ends M (M.initCfg y) v out)
    (he : crossingSeq M x u p = crossingSeq M y v p)
    {out' : List Bool} (h₃ : Ends M (M.initCfg z) T out') :
    out' = out ∧ crossingSeq M z T p = crossingSeq M x u p := by
  obtain ⟨w,hw,htr⟩ := combine hp hx hy h₁ h₂ he
  have hu : M.Computes z out' := ⟨T,h₃⟩
  have hv := stable h₃.1 hw.1 p
  rw [trace_eq,trace_eq] at hv
  exact ⟨hu.unique ⟨w,hw⟩,hv.trans htr⟩

end Trail

end QGCT.Catalog.Split
