module

public import QGCT.Catalog.SATLanding

/-!
# Exact three-run replay for adaptive fair flips

The active pair has the same local offset. A side change resets the
offset for the active pair and for the waiting run. Induction consumes
the actual coin list of the spliced run, whose time bound can be given
independently of the two source runs.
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

namespace Coins

open Trail

variable {P : MultiTapePTM k Bool Q} {x y z ca cb cc : List Bool}
  {a : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {e : Bool} {i : Addr} {σ : Addr → Bool}

variable {j r s : ℕ} {out out' : List Bool}

theorem replay (hx : Face p e x z) (hy : Face p (!e) y z)
    (ha : Trail.side p a = e) (hb : Trail.side p b' = e) (hc : Align a c)
    (h₁ : Branch P p σ a (j,r) ca out) (h₂ : Branch P p σ b' (j,s) cb out)
    (h₃ : Branch P p σ c (j,r) cc out') (he : scan P p a ca = scan P p b' cb) :
    out' = out ∧ scan P p c cc = scan P p a ca := by
  induction cc generalizing x y a b' c ca cb j r s e with
  | nil => exact matched_stop h₁ h₃ hc (Or.inr h₃.halted)
  | cons f cc ih =>
    cases ca with
    | nil => exact matched_stop h₁ h₃ hc (Or.inl h₁.halted)
    | cons t ca =>
      obtain rfl := (match_cons.mp h₃.matched).1.symm.trans (match_cons.mp h₁.matched).1
      have ht := hc.advance (move P f) hx ha
      have hj := hc.jump_eq (move P f) p ht
      have h₁' := h₁.next
      have h₃' := h₃.next
      rw [advance] at h₁'
      rw [advance,← hc.side_eq,← ht.side_eq] at h₃'
      rw [scan,scan,hj]
      rw [List.append_cancel_left_eq]
      by_cases hm : Trail.side p a = Trail.side p ((move P f).step a)
      · rw [scan,jump,ite_eq_left hm,List.nil_append] at he
        rw [ite_eq_left hm] at h₁' h₃'
        exact ih hx hy (hm.symm.trans ha) hb ht h₁' h₂ h₃' he
      rw [scan,jump,ite_eq_right hm,List.singleton_append] at he
      rw [ite_eq_right hm] at h₁' h₃'
      obtain ⟨b,l,hB,hb',hp',hs',he'⟩ := land h₂ hb he.symm
      have ho := opposite ha hm
      have hz : Align b ((move P f).step c) :=
        ⟨hs'.trans ht.1,hp'.trans (((reach hm).trans (congrArg (atCut p) ho)).symm.trans ht.2)⟩
      obtain ⟨hw,hu⟩ := ih hy (by simpa using hx) hb' ho hz hB h₁' h₃' he'
      exact ⟨hw,hu.trans he'⟩

theorem rectangular (hp : 1 ≤ p) (hx : Face p true x z) (hy : Face p false y z)
    (h₁ : Branch P p σ (P.toNTM.initCfg x) (0,0) ca out)
    (h₂ : Branch P p σ (P.toNTM.initCfg y) (0,0) cb out)
    (h₃ : Branch P p σ (P.toNTM.initCfg z) (0,0) cc out')
    (he : scan P p (P.toNTM.initCfg x) ca = scan P p (P.toNTM.initCfg y) cb) :
    out' = out ∧ scan P p (P.toNTM.initCfg z) cc = scan P p (P.toNTM.initCfg x) ca := by
  have hs (x : List Bool) : Trail.side p (P.toNTM.initCfg x) = true := by
    apply decide_eq_true
    change (1 : Fin (x.length+2)).val ≤ p
    simpa using hp
  have hc : Align (P.toNTM.initCfg x) (P.toNTM.initCfg z) := by
    refine ⟨rfl,?_⟩
    change (1 : Fin (x.length+2)).val = (1 : Fin (z.length+2)).val
    simp
  exact replay hx hy (hs x) (hs y) hc h₁ h₂ h₃ he


end Coins

end QGCT.Catalog.Split
