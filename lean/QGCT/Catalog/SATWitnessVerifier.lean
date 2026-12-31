module

public import QGCT.Catalog.SATWitnessSpend

/-!
# Applying the witness tradeoff to framed SAT verifiers

Every yes instance can choose any witness of length at most g.
No instances must be sound against every witness. The machines
need only meet the resource bounds on the panel with arbitrary
appended certificates.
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

namespace Witness

open Parity

variable {r j a g q : ℕ}

open Coins

variable {P : MultiTapePTM k Bool Q} {w : List Bool} {v : ℝ}

structure Verifier (P : MultiTapePTM k Bool Q) (d p q g T S : ℕ)
    (v : ℝ) : Prop extends Budget P d p q T S where
  complete : ∀ z : Point d, Parity.target z = true →
    ∃ w : List Bool, w.length ≤ g ∧ 2/3 ≤ rate P T (pair p q w z) true
  sound : ∀ z : Point d, Parity.target z = false →
    ∀ w, rate P T (pair p q w z) true ≤ v

def audit (P : MultiTapePTM k Bool Q) (d p q g T S j : ℕ)
    (w : Lookup.Node g) (i : Mark p q) (z : Point d) :=
  chance P T S j w.val i z

theorem count (g : ℕ) : Fintype.card (Lookup.Node g) ≤ 2^(g+1) := by
  rw [← Nat.card_eq_fintype_card]
  exact (Lookup.bound g).le

variable [Finite Q]

theorem Verifier.test (H : Verifier P d p q g T S v) (hj : 0 < j)
    (ht : 6*(costBits k Q T S*T) ≤ gapLength p q*j) :
    Test j v (audit P d p q g T S j) where
  nonneg _ _ _ := chance_nonneg _
  local_law w i := H.toBudget.mixture w.val i hj
  complete z hz := by
    obtain ⟨w,hw,hc⟩ := H.complete z hz
    exact ⟨Lookup.node g w hw,retained P p q T S j w z hj ht hc⟩
  sound z hz w i := (chance_mono fun _ h => h.1).trans (H.sound z hz w.val)

theorem Verifier.two_sided (H : Verifier P d p q g T S (1/3))
    (hp : 0 < gapLength p q) :
    gapLength p q*d < (g+5)*(24*(costBits k Q T S*T)+10*gapLength p q) := by
  let _ : Nonempty (Mark p q) := ⟨⟨0,hp⟩⟩
  let b := costBits k Q T S*T
  let j := 6*b / gapLength p q + 1
  have hj : 6*b ≤ gapLength p q*j := (Nat.lt_mul_div_succ _ hp).le
  have hu : gapLength p q*j ≤ 6*b+gapLength p q := by
    unfold j
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hd := (H.test (Nat.succ_pos _) hj).two_sided (count g)
  calc
    _ < gapLength p q * ((g+1+4)*(4*j+6)) := Nat.mul_lt_mul_of_pos_left hd hp
    _ = (g+5)*(4*(gapLength p q*j)+6*gapLength p q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by change _ ≤ 24*b + _; omega)

theorem Verifier.one_sided (H : Verifier P d p q g T S 0)
    (hp : 0 < gapLength p q) :
    gapLength p q*d < gapLength p q*(2*g+14)+12*(costBits k Q T S*T) := by
  let _ : Nonempty (Mark p q) := ⟨⟨0,hp⟩⟩
  let b := costBits k Q T S*T
  let j := 6*b / gapLength p q + 1
  have hj : 6*b ≤ gapLength p q*j := (Nat.lt_mul_div_succ _ hp).le
  have hu : gapLength p q*j ≤ 6*b+gapLength p q := by
    unfold j
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hd := (H.test (Nat.succ_pos _) hj).one_sided (count g)
  calc
    _ < gapLength p q * (2*(g+1+5+j)) := Nat.mul_lt_mul_of_pos_left hd hp
    _ = gapLength p q*(2*g+12)+2*(gapLength p q*j) := by ring
    _ ≤ gapLength p q*(2*g+12)+2*(6*b+gapLength p q) := by gcongr
    _ = _ := by unfold b; ring


end Witness

end QGCT.Catalog.Split
