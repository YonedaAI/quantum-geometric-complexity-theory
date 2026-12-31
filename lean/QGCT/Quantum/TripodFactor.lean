module

public import QGCT.Quantum.SurplusPair

/-!
# Factoring two binary readers with a common gate operand

If the readers use the same operation, distributivity moves the common operand to the final gate. Both changed lines now use earlier operands. Opposite operations are already excluded by absorption.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod


variable {n : ℕ} {C : Circuit signature n 1} {i j : Fin n}
  {p q g y : Fin C.size}

/-- Two independent readings of one gate cannot be sent to a common
binary receiver if one of the readings is private. -/
theorem distinct (hn : Normal C) (a : Binary C p) (b : Binary C q)
    (d : Binary C g) (ep : Reads C i p) (eq : Reads C j q)
    (yp : Feeds C y p) (yq : Feeds C y q) (pg : Feeds C p g) (qg : Feeds C q g)
    (ne : p ≠ q) (hs : Sole C p g) (ho : C.outputs 0 ≠ .gate p) : False := by
  have he : bit C p = bit C q := by
    by_contra h
    exact opposite_exits hn a b d yp yq h pg qg
  have hp := a.both ep yp (by intro h;contradiction)
  have hq := b.both eq yq (by intro h;contradiction)
  have hg := d.both pg qg (fun e => ne (Wire.gate.inj e))
  have py := before yp
  have gy := py.trans (before pg)
  have gq := before qg
  let u : Line signature n C.size := Surplus.join (bit C g) (.input i) (.input j)
  let v : Line signature n C.size := Surplus.join (bit C p) (.gate p) (.gate y)
  let L (t) := if t = p then u else if t = g then v else C.program.lines t
  have lp : L p = u := ite_eq_left rfl
  have lg : L g = v := by simp [L,(before pg).ne.symm]
  have hl : Legal L := by
    intro t
    by_cases ht : t = p
    · subst t
      rw [lp]
      exact legal_join _ _ _ _ (Nat.zero_le _) (Nat.zero_le _)
    by_cases e : t = g
    · subst t
      rw [lg]
      exact legal_join _ _ _ _ (earlier pg) gy
    rw [show L t = C.program.lines t by simp [L,ht,e]]
    exact legal C t
  suffices h : expense C.program ≤ ∑ t, price (L t) by
    apply (not_lt_of_ge h)
    have up : price u < price (C.program.lines p) := by
      rw [hp.price_eq]
      unfold u
      rw [price_join]
      simp [Wire.rank]
    have gv : price v < price (C.program.lines g) := by
      rw [hg.price_eq]
      unfold v
      rw [price_join]
      have := before yq
      simp [Wire.rank,this]
    apply sum_lt_sum
    · intro t _
      by_cases e : t = p
      · subst t;rw [lp];exact up.le
      by_cases e' : t = g
      · subst t;rw [lg];exact gv.le
      simp [L,e,e']
    exact ⟨p,mem_univ _,by rw [lp];exact up⟩
  apply hn.rewrite L hl
  intro x z hx hz
  have zv : z (.gate p) = logic (bit C g) (x i) (x j) := by
    rw [hz p,lp]
    unfold u
    rw [read_join,hx,hx]
  suffices h : ∀ w, w ≠ .gate p → z w = traceAt C x w from h _ ho
  intro w
  induction w using WellFounded.induction (measure Wire.rank).wf with
  | h w ih =>
    intro hw
    cases w with
    | input i => exact hx i
    | gate t =>
      by_cases ht : t = g
      · subst t
        have hy := ih (.gate y) (show Wire.rank (n:=n) (Wire.gate y) <
          Wire.rank (n:=n) (Wire.gate g) from Nat.succ_lt_succ gy) (fun e => py.ne (Wire.gate.inj e))
        rw [hz g,lg]
        unfold v
        rw [read_join,zv,hy,hg.eval,hp.eval,hq.eval,← he]
        exact (show ∀ b c u v t, logic b (logic c u v) t =
          logic c (logic b u t) (logic b v t) by decide) _ _ _ _ _
      have nt : t ≠ p := fun e => hw (congrArg _ e)
      rw [hz t,show L t = C.program.lines t by simp [L,nt,ht],trace_gate]
      unfold Surplus.read
      refine congrArg _ (funext fun e => ih ((C.program.lines t).wires e)
        (Nat.lt_succ_of_le (legal C t e)) ?_)
      exact fun ne => ht (hs t (mem_image.mpr ⟨e,mem_univ _,ne⟩))

end QGCT.Quantum.Tripod
