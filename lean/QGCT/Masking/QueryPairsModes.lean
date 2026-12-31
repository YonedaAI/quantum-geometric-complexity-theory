module

public import QGCT.Masking.QueryPairsSystem

/-!
# The unrestricted coefficient system is exact below dimension n

Decompose a cycle into tuple Walsh modes. With k<n there is a
nonzero direction annihilating all k frequencies of each mode.
Prepending that direction gives a primitive in the same system.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Pairs

open Chain Rigidity

variable {n k : ℕ} {F : System n k}

def translateBy (y x : Tuple n k) : Tuple n k := fun i => shift (y i) (x i)

theorem translate_move (a : BitString n) (e : BitString k) (y x : Tuple n k) :
    translateBy y (move a e x) = move a e (translateBy y x) := by
  funext i
  cases hi : e i <;> simp [translateBy,move,pair,hi,Noise.shift_assoc,shift_comm a (y i)]

theorem translate_same (a : BitString n) (e : BitString k) (y x : Tuple n k) :
    translateBy (move a e y) (move a e x) = translateBy y x := by
  funext i
  cases hi : e i <;> simp [translateBy,move,pair,hi,Noise.shift_assoc]
  rw [shift_comm _ a,shift_twice]

theorem direction (hn : k < n) (w : Tuple n k) :
    ∃ a : Dir n, ∀ i, chi (w i) a.val = 1 := by
  let v : BitString n → BitString k := fun x i => decide (chi (w i) x = 1)
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt v
    (by rw [rows,rows]; exact Nat.pow_lt_pow_right (by decide) hn)
  refine ⟨⟨shift x y,mt (Noise.shift_to_zero x y).mp hne⟩,?_⟩
  intro i
  have h : chi (w i) x = 1 ↔ chi (w i) y = 1 := decide_eq_decide.mp (congrFun he i)
  change chi (w i) (shift x y) = 1
  rw [chi_shift]
  rcases sq_eq_one_iff.mp (chi_sq (w i) x) with hx|hx
  · simp [hx,h.mp hx]
  have hy := (sq_eq_one_iff.mp (chi_sq (w i) y)).resolve_left
    (mt h.mpr (by simp [hx]))
  simp [hx,hy]

def freq (w y : Tuple n k) : ℂ := ∏ i, (chi (w i) (y i):ℂ)

theorem freq_move (w : Tuple n k) (a : Dir n) (ha : ∀ i, chi (w i) a.val = 1)
    (e : BitString k) (x : Tuple n k) : freq w (move a.val e x) = freq w x := by
  apply prod_congr rfl
  intro i _
  cases hi : e i <;> simp [move,pair,hi,chi_shift,ha]

theorem chi_sum (x : BitString n) :
    ∑ w, (chi w x:ℂ) = if x = origin n then (2:ℂ)^n else 0 := by
  have he := Rigidity.orthogonality x (origin n)
  have h (w : BitString n) : chi (origin n) w = 1 := by rw [chi_comm]; exact Rigidity.chi_origin w
  simp only [h,mul_one] at he
  simp_rw [chi_comm _ x]
  rw [← Int.cast_sum,he]
  split <;> simp_all

theorem freq_sum (y : Tuple n k) :
    ∑ w, freq w y = if y = (fun _ => origin n) then ((2:ℂ)^n)^k else 0 := by
  unfold freq
  rw [← Fintype.prod_sum (fun (i : Fin k) (x : BitString n) => (chi x (y i):ℂ))]
  simp_rw [chi_sum]
  simp [prod_ite_zero,funext_iff]

def mode (w : Tuple n k) (F : System n k) (x : Tuple n k) :=
  ∑ y, freq w y • F (translateBy y x)

theorem Stable.mode (h : Stable F) (w : Tuple n k) : Stable (Pairs.mode w F) := by
  intro L a ha e x
  unfold Pairs.mode
  rw [chain_sum,chain_sum]
  apply sum_congr rfl
  intro y _
  rw [smul_apply,smul_apply,translate_move,h L a ha]

theorem mode_fixed (w : Tuple n k) (a : Dir n) (ha : ∀ i, chi (w i) a.val = 1)
    (e : BitString k) (x : Tuple n k) :
    mode w F (move a.val e x) = mode w F x := by
  symm
  apply Fintype.sum_equiv ((move_twice a.val e).toPerm _)
  intro y
  change _ = freq w (move a.val e y) • F (translateBy (move a.val e y) _)
  rw [freq_move w a ha,translate_same]

theorem mode_sum (F : System n k) (x : Tuple n k) :
    ∑ w, mode w F x = ((2:ℂ)^n)^k • F x := by
  unfold mode
  rw [sum_comm]
  simp_rw [← sum_smul,freq_sum]
  have he : translateBy (fun _ => origin n) x = x := by funext i; simp [translateBy]
  simp [ite_smul,he]

theorem exact_empty (hn : k < n) : Exact n (∅ : Finset (Fin k × Fin k)) := by
  intro F hF _ hz
  choose a ha using direction hn
  let Y : Tuple n k → System n k := fun w x => prepend (a w) (mode w F x)
  have hy (w) : Stable (Y w) := (hF.mode w).cone _ (mode_fixed w _ (ha w))
  let r := ((2:ℂ)^n)^k
  refine ⟨fun x => r⁻¹ • ∑ w, Y w x,(Stable.total hy).scale _,by simp [Avoids],?_⟩
  intro x
  have hh (w) : boundary (Y w x) = mode w F x := by
    unfold Y
    rw [contract]
    have hu : boundary (mode w F x) = 0 := by simp [mode,map_sum,map_smul,hz _]
    rw [hu,map_zero,sub_zero]
  rw [map_smul,map_sum]
  simp_rw [hh]
  rw [mode_sum]
  exact inv_smul_smul₀ (by unfold r; positivity) _

end Coherent.Pairs

end QGCT.Masking
