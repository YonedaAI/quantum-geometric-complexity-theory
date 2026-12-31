module

public import QGCT.Interferometer.Selection

/-!
# Two amplitudes per phase suffice to read the entire reachable space
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open QGCT.Tomography QGCT.Rotor

namespace QGCT.Interferometer

def probe (b : Bool) (w : Word) : Hilbert →ₗ[ℂ] ℂ where
  toFun v := v (b::w) / scale w
  map_add' _ _ := add_div _ _ _
  map_smul' a v := by
    change a * v (b::w) / scale w = a * (v (b::w) / scale w)
    rw [mul_div_assoc]

variable {z : Word → Circle} {L : ℕ} {u : Hilbert}

theorem equal_probes (hu : u ∈ ball (device z) input L) (b : Bool)
    {v w : Word} (h : z v = z w) : probe b v u = probe b w u := by
  rw [← state_span] at hu
  induction hu using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨⟨⟨⟩,p,hp⟩,rfl⟩ := h'
    change run (device z) (input ()) p (b::v) / scale v =
      run (device z) (input ()) p (b::w) / scale w
    rw [blocks,blocks,h,mul_div_cancel_right₀ _ (scale_ne v),mul_div_cancel_right₀ _ (scale_ne w)]
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
  | smul _ _ _ h₁ => rw [map_smul,map_smul,h₁]

theorem idle_zero (hu : u ∈ ball (device z) input L) : u [] = 0 := by
  rw [← state_span] at hu
  induction hu using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨⟨⟨⟩,p,hp⟩,rfl⟩ := h'
    exact idle z p
  | zero => rfl
  | add a b _ _ h₁ h₂ => change a [] + b [] = 0; rw [h₁,h₂,add_zero]
  | smul r a _ h₁ => change r * a [] = 0; rw [h₁,mul_zero]

variable {r : ℕ} (z : Word → Circle) (L : ℕ) (a : Fin r → Word)

def readout : ball (device z) input L →ₗ[ℂ] (Bool × Fin r → ℂ) :=
  LinearMap.pi fun p => (probe p.1 (a p.2)).comp (ball (device z) input L).subtype

theorem separates (h : ∀ v, ∃ i, z v = z (a i)) : Function.Injective (readout z L a) := by
  intro u v he
  apply Subtype.ext
  apply lp.ext
  funext w
  cases w with
  | nil => rw [idle_zero u.property,idle_zero v.property]
  | cons b w =>
    obtain ⟨i,hi⟩ := h w
    have he' : probe b (a i) u.val = probe b (a i) v.val := congrFun he (b,i)
    rw [← equal_probes u.property b hi,← equal_probes v.property b hi] at he'
    exact (div_left_inj₀ (scale_ne w)).mp he'

theorem upper (h : ∀ v, ∃ i, z v = z (a i)) :
    finrank ℂ (ball (device z) input L) ≤ 2*r := by
  have he := LinearMap.finrank_le_finrank_of_injective (separates z L a h)
  rwa [finrank_pi,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at he

theorem compress (h : ∀ v, ∃ i, z v = z (a i)) : Global (signal z) (2*r) :=
  ((selection z).rigidity _).mpr (((selection z).recognize r).mpr (upper z r a h))

end QGCT.Interferometer
