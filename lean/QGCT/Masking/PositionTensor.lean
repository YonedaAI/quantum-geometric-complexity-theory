module

public import QGCT.Masking.WalshExpansion
public import QGCT.Masking.PositionUpper

/-!
# One even tensor restricted to prescribed position pools

The measurements are individual entries, allowing repetitions, of
a single order 2t. Each tuple is contained in one pool. There is no
need to compare the entire row distributions of the pools.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Rigidity

namespace Positions

variable {n k t m B : ℕ} {F G : Family n} {f g : BooleanFunction n}

def Measured (F : Family n) (t : ℕ) (f g : BooleanFunction n) : Prop :=
  ∀ U ∈ F, ∀ xs : Fin (2*t) → BitString n, (∀ i, xs i ∈ U) → moment f xs = moment g xs

def TensorReconstructs (B t : ℕ) (F : Family n) : Prop :=
  ∀ f g, Measured F t f g → ∀ H : BooleanFunction n → Prop, H g →
    ∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f

theorem Profiles.measured (h : Profiles F f g) (t : ℕ) : Measured F t f g :=
  fun U hu => (h U hu).moment_eq

theorem Measured.mono (h : Measured F t f g) (hs : G ⊆ F) : Measured G t f g :=
  fun U hu => h U (hs hu)

theorem Measured.symm (h : Measured F t f g) : Measured F t g f :=
  fun U hu xs hx => (h U hu xs hx).symm

theorem repeat_moment (f : BooleanFunction n) (xs : Fin m → BitString n) (x : BitString n)
    (d : ℕ) : moment f (Fin.append xs (fun _ : Fin (2*d) => x)) = moment f xs := by
  rw [← zmoment_cast,← zmoment_cast]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [Fin.prod_univ_add]
  simp [Fin.append_left,Fin.append_right,pow_mul]

theorem Measured.lower (h : Measured F t f g) (hk : 0 < k) (ht : k ≤ t) :
    Measured F k f g := by
  intro U hu xs hx
  have he (ℓ : ℕ) (hl : ℓ = 2*t) (ys : Fin ℓ → BitString n) (hy : ∀ i, ys i ∈ U) :
      moment f ys = moment g ys := by subst ℓ;exact h U hu ys hy
  let x := xs ⟨0,by omega⟩
  rw [← repeat_moment f xs x (t-k),← repeat_moment g xs x (t-k)]
  apply he _ (by omega)
  intro i
  cases i using Fin.addCases with
  | left i => simpa using hx i
  | right i => simpa using hx ⟨0,by omega⟩

theorem Measured.covered (h : Measured F t f g) (hk : 0 < k) (ht : k ≤ t)
    (hc : ∀ xs : Fin (2*k) → BitString n, ∃ U ∈ F, ∀ i, xs i ∈ U) :
    EvenAgreement f g k := by
  intro xs
  obtain ⟨U,hu,hx⟩ := hc xs
  exact h.lower hk ht _ hu xs hx

theorem TensorReconstructs.profiles (h : TensorReconstructs B t F) : Reconstructs B F :=
  fun f g hp => h f g (hp.measured _)

theorem TensorReconstructs.size_le (h : TensorReconstructs B t F) (hp : Measured F t f g) :
    size f ≤ reconstruction n B (size g) := by
  obtain ⟨v,rfl⟩ := h _ _ hp (Small (size g)) le_rfl
  exact ensemble_bound v

theorem TensorReconstructs.price_le (h : TensorReconstructs B t F) (hp : Measured F t f g) :
    batchSize f ≤ reconstruction n B (batchSize g) := by
  obtain ⟨v,rfl⟩ := h _ _ hp (Cheap (batchSize g)) (Nat.le_ceil _)
  exact Nat.ceil_le.mpr (batch_ensemble v)

theorem full_majority (h : EvenAgreement f g t) (ht : 0 < t) (hB : 0 < B)
    (hr : 2^n ≤ B^(2*t)) {H : BooleanFunction n → Prop} (hg : H g) :
    ∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f := by
  have he : Conditioned.Equal f g univ univ (2*t) := h
  exact he.majority (mem_univ _) univ_nonempty hB ht (by simpa [BitString]) hg

end Positions

end QGCT.Masking
