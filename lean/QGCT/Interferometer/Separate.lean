module

public import QGCT.Interferometer.Modes

/-!
# Every distinct phase spends exactly two dimensions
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

variable {z : Word → Circle} {r d L : ℕ} {a : Fin r → Word}

theorem surjects (h : Flat (device z) input L) (ha : Function.Injective (z ∘ a)) :
    Function.Surjective (readout z L a) := by
  intro f
  obtain ⟨u,hu⟩ := reach h ha false (fun i => f (false,i))
  obtain ⟨v,hv⟩ := reach h ha true (fun i => f (true,i))
  refine ⟨u+v,?_⟩
  funext ⟨b,i⟩
  change probe b (a i) (u.val+v.val) = f (b,i)
  rw [map_add,hu,hv]
  cases b <;> simp

theorem lower (h : Global (signal z) d) (ha : Function.Injective (z ∘ a)) : 2*r ≤ d := by
  have he := ((selection z).rigidity d).mp h
  have hf : Flat (device z) input d := odd_unique.mp (he.mono (by omega))
  have hd := LinearMap.finrank_le_finrank_of_surjective (surjects hf ha)
  rw [finrank_pi,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hd
  have ht := (even.mp (h.possible (2*d))).2.2
  unfold signal at ht
  rw [even_rank] at ht
  exact hd.trans ht

theorem finite (ha : Function.Injective (z ∘ a)) (hv : ∀ v, ∃ i, z v = z (a i)) :
    Global (signal z) d ↔ 2*r ≤ d := by
  refine ⟨fun h => lower h ha,fun hd => ?_⟩
  exact ((selection z).rigidity d).mpr ((((selection z).rigidity _).mp (compress z a hv)).mono hd)

theorem exact_cost (ha : Function.Injective (z ∘ a)) (hv : ∀ v, ∃ i, z v = z (a i))
    (N d : ℕ) : Possible (signal z) N d ↔ min (N+1) (2*r) ≤ d := by
  rw [signal,(selection z).compression,← signal,finite ha hv,min_le_iff]
  omega

theorem infinite (ha : ∀ r : ℕ, ∃ a : Fin r → Word, Function.Injective (z ∘ a)) (N d : ℕ) :
    Possible (signal z) N d ↔ N < d := by
  rw [signal,(selection z).compression]
  apply or_iff_left
  intro he
  obtain ⟨a,hh⟩ := ha (d+1)
  have := lower he hh
  omega

end QGCT.Interferometer
