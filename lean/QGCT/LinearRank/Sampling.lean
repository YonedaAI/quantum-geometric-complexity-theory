module

public import QGCT.LinearRank.Experiment

/-!
# Symmetrization by sampling truth tables

The assignment to each row consists of six uniform independent bits.
A pointwise involution exchanges one bit of each row with a fresh table.
This proves independence from any earlier collection of columns left fixed
by that involution, using only equivalences of finite sets.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical BigOperators
open Finset

variable {Ω : Type*}

def instanceAt (ω : Ω → Row) (f : Bit) : Table Ω := f ∘ ω

/-- A readout and a replacement operation exchanging that readout
with a new bit. Every entry of the side information is preserved. -/
structure Exchange (f : Bit) (S : Bits) where
  put : Row → Bool → Row
  read (x : Row) (t : Bool) : f (put x t) = t
  undo (x : Row) (t : Bool) : put (put x t) (f x) = x
  fixed : ∀ h ∈ S, ∀ x t, h (put x t) = h x

namespace Exchange

variable {f : Bit} {S : Bits} (e : Exchange f S)

def swap (ω : (Ω → Row) × Table Ω) : (Ω → Row) × Table Ω :=
  (fun x => e.put (ω.1 x) (ω.2 x), instanceAt ω.1 f)

theorem swap_inv : Function.Involutive (e.swap (Ω := Ω)) := by
  intro ω
  apply Prod.ext <;> funext x
  · exact e.undo _ _
  · exact e.read _ _

theorem swap_image (ω : (Ω → Row) × Table Ω) :
    instanceAt (e.swap ω).1 '' S = instanceAt ω.1 '' S := by
  apply Set.image_congr
  intro h hh
  funext x
  exact e.fixed h hh _ _

end Exchange

namespace Rank

variable [Fintype Ω] [DecidableEq Ω] (p : Rank (Table Ω))

def sample : Rank Bit :=
  Rank.average fun ω : Ω → Row => p.pull (instanceAt ω)

def mean := 𝔼 t, p.value {t}
def after (S : Tables Ω) := 𝔼 t, p.gain {t} S

theorem sample_value (S : Bits) :
    p.sample.value S = 𝔼 ω, p.value (instanceAt ω '' S) := rfl

theorem sample_symm : Symmetric p.sample := by
  intro e S
  rw [sample_value, sample_value]
  apply Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl Ω) e)
  intro ω
  rw [Set.image_image]
  rfl

theorem sample_ingleton (h : p.Ingleton) : p.sample.Ingleton :=
  Rank.Ingleton.average _ (fun ω => h.pull (instanceAt ω))

theorem sample_gates {b : ℝ} (g : GateBound p b) : GateBound p.sample b :=
  GateBound.average _ (fun ω => g.pull ω)

theorem sample_gain (f : Bit) (S : Bits) :
    p.sample.gain {f} S = 𝔼 ω, p.gain {instanceAt ω f} (instanceAt ω '' S) := by
  simp only [gain, sample_value, Set.image_union, Set.image_singleton, Finset.expect_sub_distrib]

/-- The fresh table can be replaced by one sampled coordinate, at
identical average conditional rank. -/
theorem exchange_gain {f : Bit} {S : Bits} (e : Exchange f S) :
    p.sample.gain {f} S = 𝔼 ω, p.after (instanceAt ω '' S) := by
  have he := Fintype.expect_equiv ((e.swap_inv (Ω := Ω)).toPerm _)
    (fun ω => p.gain {instanceAt ω.1 f} (instanceAt ω.1 '' S))
    (fun ω => p.gain {ω.2} (instanceAt ω.1 '' S)) (fun ω => by
      change _ = p.gain {(e.swap ω).2} (instanceAt (e.swap ω).1 '' S)
      rw [e.swap_image]
      rfl)
  rw [← univ_product_univ, Finset.expect_product, Finset.expect_product] at he
  simp only [Fintype.expect_const] at he
  rw [p.sample_gain]
  exact he

theorem sample_marginal : marginal p.sample = p.mean := by
  let e : Exchange x₁ ∅ :=
    ⟨fun x t => (((t, x.1.1.2), x.1.2), x.2), fun _ _ => rfl, fun _ _ => rfl,
      fun _ h => False.elim h⟩
  simpa only [marginal, mean, gain_empty, Set.image_empty, after, Fintype.expect_const] using p.exchange_gain e

/-- A sufficient stationary condition on the residual rank after fixing
a background. The coefficient is twice 247 times the sum of 0 through 5. -/
def Stationary : Prop := ∀ S, 7410 * (p.mean - p.after S) ≤ p.value S

theorem stationary_step (h : p.Stationary) {f : Bit} {S : Bits} (e : Exchange f S) :
    7410 * (marginal p.sample - p.sample.gain {f} S) ≤ p.sample.value S := by
  have he := Finset.expect_le_expect (s := univ) (fun ω _ => h (instanceAt ω '' S))
  rw [← Finset.mul_expect, Finset.expect_sub_distrib, Fintype.expect_const] at he
  rw [p.sample_marginal, p.exchange_gain e, p.sample_value]
  exact he

end Rank

end QGCT.LinearRank
