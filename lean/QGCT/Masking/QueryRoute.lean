module

public import QGCT.Masking.QueryMultiplier
public import QGCT.Moments.Interference

/-!
# Routing translated sample addresses through one query register

The workspace stores a list of sample indices and a flag. Reversible
address changes perform the relative reads. The response target uses
the sign state throughout.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent.Amplifier

open QGCT.Moments

variable {n m d B : ℕ} {V : Type*} [Fintype V]

def route (p : V → BitString n) (s : V → Bool) (x : Flagged n V) : Flagged n V :=
  WithLp.toLp 2 fun i => tone (s i.1.2.1) *
    x ((shift (p i.1.2.1) i.1.1,i.1.2),i.2)

theorem route_inv (p : V → BitString n) (s : V → Bool) : Function.Involutive (route p s) := by
  intro x
  apply PiLp.ext
  intro i
  simp [route,← mul_assoc]

def move (p : V → BitString n) (s : V → Bool) : Flagged n V ≃ₗᵢ[ℂ] Flagged n V where
  toFun := route p s
  invFun := route p s
  left_inv := route_inv p s
  right_inv := route_inv p s
  map_add' x y := by apply PiLp.ext; intro i; simp [route,mul_add]
  map_smul' c x := by apply PiLp.ext; intro i; simp [route,mul_left_comm]
  norm_map' x := by
    change ‖route p s x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_prod_type_right]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro v _
    apply Fintype.sum_equiv (Rigidity.translate (p v))
    intro a
    simp [route]

theorem move_apply (p : V → BitString n) (s : V → Bool) (x : Flagged n V)
    (a : BitString n) (v : V) (b c : Bool) :
    move p s x ((a,(v,b)),c) = tone (s v) * x ((shift (p v) a,(v,b)),c) := rfl

abbrev Index (m d : ℕ) := Fin d → Fin m

def position (z : Fin m → BitString n) (j : ℕ) (v : Index m d) :=
  if h : j < d then z (v ⟨j,h⟩) else origin n

variable {z : Fin m → BitString n} {f : BooleanFunction n}

def unitaries (d : ℕ) (hb : Bounded B f z) : Gates n (Index m d × Bool)
  | 0 => (first _ hb).trans (move (position z 0) (fun _ => false))
  | j+1 => (move (position z j) (f ∘ position z j)).trans
      (move (position z (j+1)) (fun _ => false))

def start (n m d : ℕ) : Flagged n (Index m d) :=
  WithLp.toLp 2 fun i => if i.1.2.2 then 0 else
    tone i.2 * Probe.amplitude (n+1) m d

theorem start_unit (n d : ℕ) (hm : 0 < m) : ‖start n m d‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq]
  simp [start,Fintype.sum_prod_type,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Probe.amplitude_sq,Index]
  rw [pow_succ]
  field_simp
  ring

theorem after_one (hb : Bounded B f z) (h : BooleanFunction n) (a : BitString n)
    (v : Index m d) (c : Bool) :
    first _ hb (bitOracle _ h (start n m d)) ((a,(v,false)),c) =
      (B:ℂ)/m * (correlation f z h a : ℂ) * (tone c * Probe.amplitude (n+1) m d) := by
  apply apply_phases hb h
  · intro x u b
    simp [start]
  · intro x
    rw [bitOracle_apply]
    simp only [start,WithLp.ofLp_toLp,Bool.false_eq_true,ite_false,tone_xor]
    ring

end Coherent.Amplifier

end QGCT.Masking
