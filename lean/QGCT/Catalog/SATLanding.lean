module

public import QGCT.Catalog.SATSampling

/-!
# State at the first crossing of a fair-coin branch

Stopping and crossing are determined locally. After a crossing, even
runs of different durations use the same next row of the coin table.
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

structure Branch (P : MultiTapePTM k Bool Q) (p : ℕ) (σ : Addr → Bool)
    (a : Cfg k Bool Q x) (i : Addr) (ca out : List Bool) : Prop where
  matched : Match P p σ a i ca
  halted : (P.stepCoins ca a).Halted
  answer : (P.stepCoins ca a).output = out

theorem Branch.next (h : Branch P p σ a i (e :: ca) out) :
    Branch P p σ ((move P e).step a) (advance (move P e) p a i) ca out :=
  ⟨(match_cons.mp h.matched).2,h.halted,h.answer⟩

theorem stop (P : MultiTapePTM k Bool Q) (p : ℕ) (ha : a.Halted) (ca : List Bool) :
    scan P p a ca = [] := by
  induction ca with
  | nil => rfl
  | cons f l ih => simp only [scan,jump,step_of_halt ha,↓reduceIte,List.nil_append,ih]

theorem matched_stop {i' : Addr} (ha : Branch P p σ a i ca out)
    (hc : Branch P p σ c i' cc out') (he : Align a c) (hh : a.Halted ∨ c.Halted) :
    out' = out ∧ scan P p c cc = scan P p a ca := by
  obtain ⟨hs,ho,_⟩ := WorkOutputSnap.mk.inj he.1
  have ha' : a.Halted := hh.elim id (fun h => hs.trans h)
  have hc' : c.Halted := hs.symm.trans ha'
  refine ⟨?_,by rw [stop _ _ ha', stop _ _ hc']⟩
  rw [← ha.answer,← hc.answer,P.stepCoins_of_halted ha',P.stepCoins_of_halted hc',ho]

theorem land {snap : WorkOutputSnap k Bool Q} {l : List (WorkOutputSnap k Bool Q)}
    (H : Branch P p σ a (j,r) ca out) (he : Trail.side p a = e)
    (htr : scan P p a ca = snap :: l) :
    ∃ (a' : Cfg k Bool Q x) (ca' : List Bool),
      Branch P p σ a' (j+1,0) ca' out ∧
      Trail.side p a' = (!e) ∧ a'.inputPos.val = atCut p (!e) ∧
      a'.workOutputSnap = snap ∧ scan P p a' ca' = l := by
  induction ca generalizing a r with
  | nil => simp [scan] at htr
  | cons f ca ih =>
    have H' := H.next
    rw [advance] at H'
    by_cases h : Trail.side p a = Trail.side p ((move P f).step a)
    · rw [scan,jump,ite_eq_left h,List.nil_append] at htr
      rw [ite_eq_left h] at H'
      exact ih H' (h.symm.trans he) htr
    rw [scan,jump,ite_eq_right h,List.singleton_append] at htr
    rw [ite_eq_right h] at H'
    have ho := opposite he h
    exact ⟨_,ca,H',ho,(reach h).trans (congrArg (atCut p) ho),List.cons.inj htr⟩


end Coins

end QGCT.Catalog.Split
