module

public import QGCT.Gap.TupleCrossingPremium

/-!
# Four exact group sizes with a uniform strict saving
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


namespace Crossing

open Edges (Pair Scheme arity tag part)

variable {g G H : ℕ}

variable {u v : BitString (arity g d)} {i j : Fin G} {s b c : Bool}

variable {P : Plan g G}


def Valid (g G H r : ℕ) :=
  G ≤ 2400 ∧ H ≤ 3400 ∧
  2^g ≤ 3*G.choose 2 ∧ 2*G.choose 2 ≤ H.choose 2 ∧
  (r+1)^2 ≤ 2*2^g ∧ 100*(2*G+H+1) ≤ 198*r

theorem parameters (h₁ : 20 ≤ g) (h₂ : g ≤ 23) : ∃ G H r, Valid g G H r := by
  interval_cases g
  · exact ⟨837,1184,1447,by unfold Valid; rw [Nat.choose_two_right,Nat.choose_two_right]; decide⟩
  · exact ⟨1183,1673,2047,by unfold Valid; rw [Nat.choose_two_right,Nat.choose_two_right]; decide⟩
  · exact ⟨1673,2366,2895,by unfold Valid; rw [Nat.choose_two_right,Nat.choose_two_right]; decide⟩
  exact ⟨2366,3346,4095,by unfold Valid; rw [Nat.choose_two_right,Nat.choose_two_right]; decide⟩

theorem large (g d r : ℕ) (hh : (r+1)^2 ≤ 2*2^g) :
    (r+1)*4^d ≤ Nat.sqrt (2*2^(arity g d)) := by
  rw [Nat.le_sqrt,← sq,mul_pow]
  apply (Nat.mul_le_mul_right _ hh).trans_eq
  rw [arity,pow_add 2 g,pow_add 2 (d+d),pow_add 2 d,
    show 4^d = (2:ℕ)^d*2^d by rw [← mul_pow]; rfl]
  ring

theorem difference (hd : 20 ≤ d) (h₁ : 20 ≤ g) (h₂ : g ≤ 23) :
    100*batchCost (library (arity g d)) 2 ≤
      198*poolCost (library (arity g d)) + 2*2^(arity g d) := by
  obtain ⟨G,H,r,hG,hH,hp,hq,hr,hm⟩ := parameters h₁ h₂
  have hc := (batch hp hq d).trans (Nat.add_le_add_left (allowance hd h₂ hG hH) _)
  have hl := Edges.lower (show 2 ≤ arity g d by unfold arity; omega)
  have hu := large g d r hr
  rw [add_mul r,one_mul] at hu
  have hh := Nat.mul_le_mul_right (4^d) hm
  rw [mul_assoc,mul_assoc] at hh
  have := smaller hd h₂
  omega

end Crossing

end Cells

end QGCT.Gap.Tuple