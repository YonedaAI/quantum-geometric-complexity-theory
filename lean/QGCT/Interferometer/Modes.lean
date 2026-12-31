module

public import QGCT.Interferometer.Read

/-!
# Vandermonde interpolation of the two channels on any chosen phases
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open QGCT.Tomography QGCT.Rotor

namespace QGCT.Interferometer

open Matrix

variable (z : Word → Circle)

def rayVec : ℕ → Hilbert
  | 0 => input ()
  | n+1 => (device z).op false ((device z).op true (rayVec n))

def packet (b : Bool) (n : ℕ) :=
  if b then (device z).op false (rayVec z n) else rayVec z n

theorem along (n : ℕ) (w : Word) :
    rayVec z n (false::w) = (z w : ℂ)^n * scale w ∧ rayVec z n (true::w) = 0 := by
  induction n with
  | zero => simp [rayVec,first,second]
  | succ n ih =>
    simp [rayVec,apply_false,apply_true,Comparison.flip,twist,ih.1,ih.2,pow_succ',mul_assoc]

theorem packet_value (b c : Bool) (v : Word) (n : ℕ) :
    probe c v (packet z b n) = if c = b then (z v : ℂ)^n else 0 := by
  change packet z b n (c::v) / scale v = _
  cases c <;> cases b <;> simp [packet,apply_false,Comparison.flip,
    (along z n v).1,(along z n v).2,scale_ne]

variable {L : ℕ} {z}

theorem packet_mem (h : Flat (device z) input L) (c : Bool) (n : ℕ) :
    packet z c n ∈ ball (device z) input L := by
  have hh : rayVec z n ∈ ball (device z) input L := by
    induction n with
    | zero => exact start_mem _ _ () _
    | succ n ih => exact h.stable false (h.stable true ih)
  unfold packet
  split
  · exact h.stable false hh
  exact hh

variable {r : ℕ} {a : Fin r → Word}

theorem reach (h : Flat (device z) input L) (ha : Function.Injective (z ∘ a))
    (c : Bool) (t : Fin r → ℂ) :
    ∃ v : ball (device z) input L, ∀ b i, probe b (a i) v.val = if b = c then t i else 0 := by
  let u : Fin r → ℂ := fun i => z (a i)
  have hu : Function.Injective u := fun _ _ he => ha (Circle.coe_inj.mp he)
  let M := vandermonde u
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hu)
  let g := M⁻¹ *ᵥ t
  have hg : M *ᵥ g = t := by unfold g; rw [mulVec_mulVec,mul_nonsing_inv M hd,one_mulVec]
  refine ⟨⟨∑ j, g j • packet z c j.val,Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (packet_mem h c j.val))⟩,?_⟩
  intro b i
  dsimp only
  rw [map_sum]
  simp only [map_smul,packet_value,smul_eq_mul]
  by_cases hb : b = c
  · simp only [hb,↓reduceIte]
    simpa only [M,mulVec,dotProduct,vandermonde_apply,u,mul_comm] using congrFun hg i
  simp [hb]

end QGCT.Interferometer
