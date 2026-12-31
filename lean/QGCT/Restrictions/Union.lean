module

public import QGCT.Restrictions.Escape

/-!
# Dimension-explicit escape probabilities for gates and parity
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Restrictions

open Cuts Locality Masking Moments
open Masking.Rigidity

variable {n m k r d : ℕ}

variable {L : ℕ}

def chargeCap (r k L : ℕ) :=
  ((r:ℝ)*2)^2 * (Real.exp 3 / 4^k + k^2 * (9/(L:ℝ)))

def missCap (r k L : ℕ) :=
  ((r:ℝ)+1)*2 * ((3/4:ℝ)^k + 8/L)

namespace Schedule

variable (S : Schedule r L)

theorem escape (f g : BooleanFunction n) (k : ℕ) :
    (S.tests n k).prob (fun a => separated a f g) ≤ chargeCap r k L := by
  let μ := S.tests n k
  let P (q : Signed r × Signed r) (a : Sample n r k) :=
    q.1.1 ≠ q.2.1 ∧ fits a f (coord q.1) ∧ fits a g (coord q.2)
  have he (q : Signed r × Signed r) :
      μ.prob (P q) ≤ Real.exp 3 / 4^k + k^2 * (9/(L:ℝ)) := by
    by_cases hn : q.1.1 = q.2.1
    · have hz : μ.prob (P q) = 0 := by simp [Law.prob,P,hn]
      rw [hz]
      positivity
    refine (μ.pr_le (fun _ h => h.2)).trans ?_
    exact S.pair_bound f g (coord_balanced q.1) (coord_balanced q.2) (two_balanced hn) k
  have hs : μ.prob (fun a => separated a f g) ≤ μ.prob (fun a => ∃ q ∈ univ, P q a) := by
    apply Law.pr_le
    rintro a ⟨u,v,h⟩
    exact ⟨(u,v),mem_univ _,h⟩
  refine hs.trans ((μ.union univ P).trans ((sum_le_sum (fun q _ => he q)).trans ?_))
  simp [Signed,chargeCap,sq,mul_add]

theorem parity_ordinary (hn : S.Fast n) (k : ℕ) :
    (S.tests n k).prob (fun a => ordinary a (Cslib.parity n)) ≤ missCap r k L := by
  let μ := S.tests n k
  let P (u : Atom r) (a : Sample n r k) := fits a (Cslib.parity n) (literal u)
  have hh : μ.prob (fun a => ordinary a (Cslib.parity n)) =
      μ.prob (fun a => ∃ u ∈ univ, P u a) := μ.pr_congr fun a => by simp [P,ordinary]
  rw [show S.tests n k = μ from rfl,hh]
  refine (μ.union univ P).trans ((sum_le_sum
    (fun u _ => S.parity_bound hn (literal u) k)).trans ?_)
  simp [missCap,Atom,Axis,mul_add]

end Schedule

end QGCT.Restrictions
