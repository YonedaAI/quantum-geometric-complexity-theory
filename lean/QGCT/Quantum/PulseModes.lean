module

public import QGCT.Quantum.PulsePalette

/-!
# Varying the two coordinates of the designated partner
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Pulse

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Token

variable {m a b r : ℕ} [NeZero a] {C : Circuit signature (m*m) 1}
    {σ : Perm (Fin b)} {i j : Fin a × Fin b}

open scoped Classical

abbrev Mode (a b : ℕ) := Fin a × Perm (Fin b)

def cycle (σ : Perm (Fin b)) (u : Mode a b) := u.2*σ*u.2⁻¹

omit [NeZero a] in
lemma cyclic (hσ : σ.IsCycleOn Set.univ) (u : Mode a b) :
    (cycle σ u).IsCycleOn Set.univ := by
  simpa [cycle] using hσ.conj (g:=u.2)

def target (σ : Perm (Fin b)) (u : Mode a b) (i : Fin a × Fin b) :=
  (i.1+u.1,cycle σ u i.2)

def options (i : Fin a × Fin b) :=
  (univ : Finset (Fin a)) ×ˢ (univ.erase i.2)

omit [NeZero a] in
lemma options_size (i : Fin a × Fin b) : (options i).card = a*(b-1) := by
  simp [options,card_erase_of_mem]

omit [NeZero a] in
lemma target_mem (hb : 2 ≤ b) (hσ : σ.IsCycleOn Set.univ) (u : Mode a b) (i : Fin a × Fin b) :
    target σ u i ∈ options i := by
  have h : (Set.univ : Set (Fin b)).Nontrivial :=
    ⟨⟨0,by omega⟩,Set.mem_univ _,⟨1,by omega⟩,Set.mem_univ _,by simp⟩
  exact mem_product.mpr ⟨mem_univ _,mem_erase.mpr ⟨(cyclic hσ u).apply_ne h (Set.mem_univ _),
    mem_univ _⟩⟩

def redirect (i j y : Fin a × Fin b) (u : Mode a b) : Mode a b :=
  (y.1-i.1,swap j.2 y.2*u.2)

lemma redirected {u : Mode a b} {y : Fin a × Fin b} (h : target σ u i = j)
    (hj : j ∈ options i) (hy : y ∈ options i) :
    target σ (redirect i j y u) i = y := by
  have hj' := (mem_erase.mp (mem_product.mp hj).2).1.symm
  have hy' := (mem_erase.mp (mem_product.mp hy).2).1.symm
  refine Prod.ext ?_ ?_
  · simp [target,redirect]
  let τ := swap j.2 y.2
  have hf : τ⁻¹ i.2 = i.2 := by
    apply τ.injective
    rw [show τ (τ⁻¹ i.2) = i.2 from τ.apply_symm_apply _]
    exact (swap_apply_of_ne_of_ne hj' hy').symm
  have he : cycle σ u i.2 = j.2 := congrArg Prod.snd h
  change (τ*u.2*σ*(τ*u.2)⁻¹) i.2 = y.2
  rw [show τ*u.2*σ*(τ*u.2)⁻¹ = τ * cycle σ u * τ⁻¹ from by simp [cycle,mul_assoc],
    Perm.mul_apply,hf,Perm.mul_apply,he]
  exact swap_apply_left _ _

end QGCT.Quantum.Pulse
