module

public import QGCT.Masking.QueryProfileDepth
public import QGCT.Masking.QueryDenseLocal

/-!
# Simultaneous failure for an unbounded range of powers

At one inverse-table normalization, every discarded power and every
contributing arithmetic place in the tail can be requested together.
All pairs in one large family pass all those tests.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

open Mixed (once)

variable {P : Prop} {L z : ℝ}

def powers (k : ℕ) (D : ℕ → ℕ) : Schedule := fun n d => {c | d ≤ D n ∧ k ≤ c}

theorem powers_small (hd : Short D) (k : ℕ) (v : ℝ) :
    Mixed.PrefixSmall (powers k D) v :=
  Mixed.small ⟨D,Mixed.sublinear hd,Eventually.of_forall fun _ _ _ hu => hu.1⟩

theorem no_orders (ha : 0 < α) (hb : 0 ≤ b) (he : b^2 < rate α k)
    (hw : ∀ n d, ∀ c ∈ W n d, k ≤ c) :
    Mixed.admitted W (adjust α b) = fun _ => ∅ := by
  ext n d
  simp only [Set.mem_empty_iff_false,iff_false]
  rintro ⟨c,hc,_,hu⟩
  have hh := (admitted_iff ha hb).mp hu
  exact he.not_ge ((pow_le_pow_right₀ (Real.one_le_rpow (by norm_num : (1:ℝ)≤2) ha.le)
    (Nat.succ_le_succ (hw n d c hc))).trans hh)

def experiments (k : ℕ) (D Q : ℕ → ℕ) (b L z : ℝ) :=
  pair (Mixed.adaptive (powers k D) b)
    (pair (Mixed.coherent (powers k D) (Mixed.physical L z) b)
      (Joint.sparse (powers k D) Q b))

theorem empty_union : Joint.union (fun _ => ∅) (fun _ => ∅) = fun _ => ∅ := by
  ext
  simp [Joint.union]

theorem high_experiments (ha : 0 < α) (hl : α ≤ 1) (hd : Short D)
    (hq : Sparsify.Geometric Q a) (hp : 1 ≤ a) (hb : 2 ≤ b) (he : a*b^2 < rate α k)
    (hL : 2 ≤ L) (hz : 1 ≤ z) :
    Profile α (fun _ => ∅) (experiments k D Q b L z) := by
  have hv := (le_mul_of_one_le_left (sq_nonneg b) hp).trans_lt he
  have h₁ := Profile.transcripts ha hl hb (powers_small hd k _) (Mixed.adaptive_probes _ b)
  have h₂ := Profile.physical ha hl hb (powers_small hd k _) hL hz
  have h₃ := Profile.supported ha hl hq hp hb (powers_small hd k _)
  have hu : ∀ n d, ∀ c ∈ Mixed.doubled (powers k D) n d, k ≤ c := by
    rintro _ _ _ ⟨_,_,_,hm⟩
    exact hm
  have ht : ∀ n d, ∀ c ∈ Mixed.down (powers k D) n d, k ≤ c := by
    rintro _ _ _ ⟨_,_,_,hm⟩
    exact hm
  have hw : (Real.sqrt a*b)^2 < rate α k := by rwa [mul_pow,Real.sq_sqrt (by positivity)]
  have hx := h₁.union (h₂.union h₃)
  rw [no_orders ha (by positivity) hv ht,no_orders ha (by positivity) hv hu,
    no_orders ha (by positivity) hw hu] at hx
  simpa only [empty_union,experiments] using hx

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H)

theorem high_places (ha : 0 < α) (hl : α ≤ 1) (hd : PolynomiallyBounded D)
    (hb : 2 ≤ b) (he : b^2 < rate α k) :
    Profile α (fun _ => ∅) (Mixed.places h s u (Dense.places H k D) b) := by
  have hw : Mixed.high_capped (Mixed.cycles H (Dense.places H k D)) (adjust α b) := by
    refine ⟨D,hd,Eventually.of_forall ?_⟩
    rintro n d _ ⟨P,hP,hp,rfl⟩ _ _
    exact (hP hp).1
  have hu := Profile.arithmetic h s u _ ha hl hb hw
  rw [Mixed.visible_eq,no_orders ha (by positivity) he] at hu
  · exact hu
  rintro n d _ ⟨P,hP,hp,rfl⟩
  exact (hP hp).2

end Coherent.Quotients.Fusion

end QGCT.Masking
