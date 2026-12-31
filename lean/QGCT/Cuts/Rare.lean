module

public import QGCT.Cuts.Sample

/-!
# Controlling the exceptional samples by biased and affine probes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

variable {C : ℝ}

theorem uneven_bound (hC : Gain C) (r : Row n) (hr : r.points ⊆ R)
    (hx : x ∈ R \ H) (hb : B ⊆ R \ H) (hd : D ∈ axes (R \ H) x)
    (hn : ¬ Typical (R \ H) B D) :
    ∃ c : Cell, ((R \ H).card:ℝ)^3 * jump (amount r H) B D ≤
      C * 2^(R.card + (R \ H).card) * seen r H (tilt c) := by
  obtain ⟨c,hc⟩ := uneven_coverage hC H R _ (tag_zero hb x D)
    (fun h => hn (tag_balanced hx hb hd h))
  refine ⟨c,(mul_le_mul_of_nonneg_right hc (jump_nonneg _ _ _)).trans ?_⟩
  rw [mul_right_comm _ ((drawPair _ _).prob _) _,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.pos.le (by positivity))
  exact Law.lower _ (fun _ => change_pos _ _ _ _) (fun _ => read_event r hr hb hd)

def coin (X : Type*) [Fintype X] [DecidableEq X] : Law (X → Bool) :=
  Law.independent fun _ => Law.uniform Bool

def outside (H : Finset (BitString n)) (b : BooleanFunction n) : BooleanFunction n :=
  fun y => if y ∈ H then false else b y

theorem fair_match (R : Finset (BitString n)) (g : BooleanFunction n) :
    1 = 2^R.card * (coin (BitString n)).prob (fun b => Match R b g) := by
  unfold coin Match
  rw [Law.cylinder]
  simp [Law.uniform]

theorem outside_match (hb : B ⊆ R \ H) {b : BooleanFunction n}
    (h : Match (R \ H) b (flag B)) : Match R (outside H b) (flag B) := by
  intro y hy
  by_cases h' : y ∈ H
  · simp [outside,h',flag,show y ∉ B from fun h'' => (mem_sdiff.mp (hb h'')).2 h']
  simp [outside,h',h y (mem_sdiff.mpr ⟨hy,h'⟩)]

def linearSeen (r : Row n) (H : Finset (BitString n)) :=
  (coin (BitString n)).mean (fun b =>
    (draw (affine n)).mean fun a => change r H (outside H b) a.val)

theorem linear_pos (r : Row n) (H : Finset (BitString n)) : 0 ≤ linearSeen r H :=
  Law.nonneg _ fun _ => Law.nonneg _ fun _ => change_pos _ _ _ _

theorem linear_budget {I : Type*} [Fintype I] (p : Model n I) (H : Finset (BitString n)) :
    ∑ i, linearSeen (p.row i) H ≤ 3 := by
  let f i b a := change (p.row i) H (outside H b) (a : (affine n).words).val
  unfold linearSeen
  rw [← Law.sum _ univ (fun i b => (draw (affine n)).mean (f i b))]
  apply Law.le_const
  intro b
  rw [← Law.sum _ univ (fun i => f i b)]
  exact Law.le_const _ fun _ => gate_budget p H _ _

end QGCT.Cuts
