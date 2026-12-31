module

public import QGCT.Masking.QueryVectorDecision

/-!
# Simultaneous comparison with both charged and unrestricted measurements
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}

open Cycles (Policy)

/-- All comparisons use the same pair of vector tables. Neither the labels,
their decoder nor the number of copies need be fixed across measurements. -/
structure Comparison (k : ℕ) (x ε y δ : ℝ) (F G : BitString n → BitString j) : Prop where
  synchronous : Synchronous k F G
  powers : ∀ (I : Type) (c d : ℕ) (R : Reader I n j c) (S : Finset (BitString n)),
    2*c*(#S:ℝ)*d ≤ x → ∀ test, R.Supports S test →
      |R.observed F (sign ∘ test)^d - R.observed G (sign ∘ test)^d| / ((2^n)^c)^d ≤ ε
  policy : ∀ (m c d : ℕ) (R : Reader (BitString m) n j c) (P : Policy m d),
    c*(#(sites R P):ℝ) ≤ x → tv R P F G ≤ ε
  effect : ∀ (m c t : ℕ) (R : Reader (BitString m) n j c) (E : Experiment m t) (L : ℝ),
    Cycles.AcceptanceBudget E L → 4*c*t*L ≤ x →
      |R.observed F E.accept - R.observed G E.accept| / (2^n)^c ≤ ε
  adaptive : ∀ (m c d l : ℕ) (R : Reader (BitString m) n j c) (P : Policy m d),
    (∀ z, #(univ.image (P.addr z)) ≤ l) → c*(l:ℝ) ≤ y → tv R P F G ≤ δ
  coherent : ∀ (m c t : ℕ) (R : Reader (BitString m) n j c) (E : Experiment m t),
    8*c*(t:ℝ)^2 ≤ y → |R.observed F E.accept - R.observed G E.accept| / (2^n)^c ≤ δ

theorem Comparison.trim (h : Comparison k x ε y δ F G) (hd : d≤k) :
    Comparison d x ε y δ F G :=
  { h with synchronous := fun _ hu => h.synchronous _ (hu.trans hd) }

def Reader.map {l : ℕ} (R : Reader I n l c) (π : BitString j → BitString l) :
    Reader I n j c where
  site := R.site
  read i w := R.read i (π ∘ w)

/-- Arbitrary joint postprocessing is allowed, even when it changes
the number of output wires. -/
theorem Comparison.map (h : Comparison k x ε y δ F G) (π : BitString j → BitString l) :
    Comparison k x ε y δ (π ∘ F) (π ∘ G) where
  synchronous d hd xs := by
    obtain ⟨e,he⟩ := h.synchronous d hd xs
    exact ⟨e,fun a i => congrArg π (he a i)⟩
  powers I c d R := h.powers I c d (R.map π)
  policy m c d R := h.policy m c d (R.map π)
  effect m c t R := h.effect m c t (R.map π)
  adaptive m c d l R := h.adaptive m c d l (R.map π)
  coherent m c t R := h.coherent m c t (R.map π)

theorem compare_guard {J : Encoder n j} (h : Sparse m l J) (hp : j+p≤m)
    (hx : 0≤x) (he : x * (2:ℝ)^((4+(l+1))*j) / 2^(n+(j+p)) ≤ ε)
    (hy : y / (2:ℝ)^p ≤ δ) (U V : Payload j) :
    Comparison 3 x ε y δ ((J.extend p).write U) ((J.extend p).write V) := by
  have hJ := h.extend hp
  have ha {z : ℝ} (hz : z≤x) :
      z*edits ((J.extend p).write U) ((J.extend p).write V)/2^(n+(j+p)) ≤ ε := by
    apply le_trans _ he
    have hh := ((J.extend p).edits_le U V).trans_eq hJ.rows
    gcongr
    exact_mod_cast hh
  exact ⟨(J.extend p).matches hJ.adjusts U V,
    fun _ _ d R _ hs _ ht => (R.power_bound _ _ ht d).trans (ha hs),
    fun _ _ _ R P hs => (tv_bound R P _ _).trans (ha hs),
    fun _ _ _ R _ _ hb hs => (effect_bound R _ _ hb).trans (ha hs),
    fun _ _ _ _ R P hl hs => (adaptive P J U V R hl).trans
      ((div_le_div_of_nonneg_right hs (by positivity)).trans hy),
    fun _ _ _ R E hs => (unrestricted J U V R E).trans
      ((div_le_div_of_nonneg_right hs (by positivity)).trans hy)⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
