module

public import QGCT.Catalog.SATPathRecord

/-!
# Splicing nondeterministic accepting paths

The active prefix supplies a locally enabled action. At a crossing,
the other accepting path supplies its continuation after its first
crossing. Only existence of a spliced accepting run is required.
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

namespace Paths

open Trail

variable {N : MultiTapeNTM k Bool Q} {x y z : List Bool}
  {a a' : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {l u v : List (MultiTapeTM k Bool Q)} {e : Bool}

theorem enter {w : WorkOutputSnap k Bool Q} {ws : List (WorkOutputSnap k Bool Q)}
    (H : Branch N a l) (he : Trail.side p a = e) (htr : scan p a l = w :: ws) :
    ∃ (a' : Cfg k Bool Q x) (l' : List (MultiTapeTM k Bool Q)),
      l'.length < l.length ∧ Branch N a' l' ∧
      Trail.side p a' = (!e) ∧ a'.inputPos.val = atCut p (!e) ∧
      a'.workOutputSnap = w ∧ scan p a' l' = ws := by
  induction l generalizing a with
  | nil => simp [scan] at htr
  | cons M l ih =>
    rw [Branch] at H
    by_cases h : Trail.side p a = Trail.side p (M.step a)
    · rw [scan,jump,ite_eq_left h,List.nil_append] at htr
      obtain ⟨a',l',ht,hh⟩ := ih H.2 (h.symm.trans he) htr
      exact ⟨a',l',ht.trans (Nat.lt_succ_self _),hh⟩
    rw [scan,jump,ite_eq_right h,List.singleton_append] at htr
    have ho := opposite he h
    exact ⟨M.step a,l,Nat.lt_succ_self _,H.2,ho,(reach h).trans (congrArg (atCut p) ho),
      List.cons.inj htr⟩

theorem stopped (H : Branch N a []) (he : Align a c) : Finish N c := by
  rw [Branch] at H
  obtain ⟨hs,ho,_⟩ := WorkOutputSnap.mk.inj he.1
  exact Finish.stopped N (hs.symm.trans H.1) (ho.symm.trans H.2)

theorem replay (n : ℕ) (hn : u.length+v.length ≤ n)
    (hx : Face p e x z) (hy : Face p (!e) y z)
    (ha : Trail.side p a = e) (hb : Trail.side p b' = e) (hc : Align a c)
    (h₁ : Branch N a u) (h₂ : Branch N b' v) (he : scan p a u = scan p b' v) :
    Finish N c := by
  induction n generalizing x y a b' c u v e with
  | zero =>
    have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
    subst u
    exact stopped h₁ hc
  | succ n ih =>
    cases u with
    | nil => exact stopped h₁ hc
    | cons M u =>
      rw [List.length_cons] at hn
      rw [Branch] at h₁
      have ht := hc.advance M hx ha
      apply Finish.prev (h₁.1.transfer hc hx ha).step
      by_cases hm : Trail.side p a = Trail.side p (M.step a)
      · rw [scan,jump,ite_eq_left hm,List.nil_append] at he
        exact ih (by omega : u.length+v.length ≤ n) hx hy (hm.symm.trans ha) hb ht h₁.2 h₂ he
      rw [scan,jump,ite_eq_right hm,List.singleton_append] at he
      obtain ⟨b,l,hl,hB,hb',hp',hs',he'⟩ := enter h₂ hb he.symm
      have ho := opposite ha hm
      have hz : Align b (M.step c) :=
        ⟨hs'.trans ht.1,hp'.trans (((reach hm).trans (congrArg (atCut p) ho)).symm.trans ht.2)⟩
      exact ih (by omega : l.length+u.length ≤ n) hy (by simpa using hx)
        hb' ho hz hB h₁.2 he'

def Record.label (A : Record N x T S) (p : ℕ) :=
  Coins.pack (min S (k*(T+1))) (scan p (N.initCfg x) A.run)

theorem splice (hp : 1 ≤ p) (hx : Face p true x z) (hy : Face p false y z)
    (A : Record N x T S) (B : Record N y T S)
    (he : A.label p = B.label p) : N.Accepts z := by
  have hs (x : List Bool) : Trail.side p (N.initCfg x) = true := by
    apply decide_eq_true
    change (1 : Fin (x.length+2)).val ≤ p
    simpa using hp
  have hc : Align (N.initCfg x) (N.initCfg z) := by
    refine ⟨rfl,?_⟩
    change (1 : Fin (x.length+2)).val = (1 : Fin (z.length+2)).val
    simp
  have hh := Coins.pack_inj (A.bounded p) (B.bounded p) he
  exact (replay _ le_rfl hx hy (hs x) (hs y) hc A.accepted B.accepted hh).accepts


end Paths

end QGCT.Catalog.Split
