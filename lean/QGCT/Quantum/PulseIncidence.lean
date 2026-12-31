module

public import QGCT.Quantum.PulseModes

/-!
# Each raw pair is selected with small frequency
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

variable {X Y : Fin a × Fin b → Fin (m*m)}
    {D : Finset (Fin (m*m) × Fin (m*m))}

abbrev Choice (a b : ℕ) := Σ _ : Mode a b, Fin a × Fin b

abbrev Trial (a b : ℕ) := Σ _ : Choice a b, Fin a × Fin b

def assign (X Y : Fin a × Fin b → Fin (m*m)) (σ : Perm (Fin b)) (p : Trial a b) :=
  let j := target σ p.1.1 p.1.2
  ((X p.1.2,Y j),redirect p.1.2 j p.2 p.1.1)

lemma assign_inj (hb : 2 ≤ b) (hσ : σ.IsCycleOn Set.univ)
    (hx : Function.Injective X) (hy : Function.Injective Y)
    {p p' : Trial a b} (hp : p.2 ∈ options p.1.2) (hp' : p'.2 ∈ options p'.1.2)
    (h : assign X Y σ p = assign X Y σ p') : p = p' := by
  rcases p with ⟨⟨u,i⟩,z⟩
  rcases p' with ⟨⟨u',i'⟩,z'⟩
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₁
  obtain rfl : i = i' := hx h₃
  have he : target σ u i = target σ u' i := hy h₄
  have hz := redirected (u:=u) (y:=z) rfl (target_mem hb hσ u i) hp
  have hz' := redirected (u:=u') (y:=z') rfl (target_mem hb hσ u' i) hp'
  rw [h₂,hz'] at hz
  subst z'
  have hu : u.1 = u'.1 := add_left_cancel (congrArg Prod.fst he)
  rw [he] at h₂
  have hv : u.2 = u'.2 := mul_left_cancel (congrArg Prod.snd h₂)
  obtain rfl : u = u' := Prod.ext hu hv
  rfl

def hits (X Y : Fin a × Fin b → Fin (m*m)) (σ : Perm (Fin b))
    (D : Finset (Fin (m*m) × Fin (m*m))) (u : Mode a b) :=
  univ.filter fun i => (X i,Y (target σ u i)) ∈ D

theorem total_hits (hb : 2 ≤ b) (hσ : σ.IsCycleOn Set.univ)
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (D : Finset (Fin (m*m) × Fin (m*m))) :
    (∑ u, (hits X Y σ D u).card)*(a*(b-1)) ≤ D.card*Fintype.card (Mode a b) := by
  let T : Finset (Choice a b) := univ.sigma (hits X Y σ D)
  let F : Finset (Trial a b) := T.sigma fun p => options p.2
  have he : F.card ≤ (D ×ˢ (univ : Finset (Mode a b))).card := by
    apply card_le_card_of_injOn (assign X Y σ)
    · intro p hp
      exact mem_product.mpr ⟨(mem_filter.mp (mem_sigma.mp (mem_sigma.mp hp).1).2).2,mem_univ _⟩
    exact fun _ h _ h' e => assign_inj hb hσ hx hy (mem_sigma.mp h).2 (mem_sigma.mp h').2 e
  simpa only [F,card_sigma,options_size,sum_const,smul_eq_mul,T,card_product,card_univ] using he

end QGCT.Quantum.Pulse
