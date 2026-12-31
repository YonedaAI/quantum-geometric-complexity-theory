module

public import QGCT.Masking.QueryQuotientTree

/-!
# Reduction to a single sequence of small quotient tables

At each input width choose one branch of maximum complexity. Every
such direction and every leaf of the quotient tree can be chosen
nonuniformly without compromising the comparison.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

open Magnitude (Resource)

abbrev Family (N : ℕ → ℕ) := (j : ℕ) → BooleanFunction (N j)

def Small (R : Resource) {N : ℕ → ℕ} (F : Family N) := PolynomiallyBounded (fun j => R (F j))

variable {R : Resource} {N M T : ℕ → ℕ} {F G : Family N} {e : ℕ → ℝ}

theorem Regular.step_small (h : Regular R) (hn : PolynomiallyBounded N) (hf : Small R F)
    (x : ∀ j, BitString (N j)) : Small R (fun j => diff (F j) (x j)) := by
  unfold Small at *
  exact (show PolynomiallyBounded (fun j => 2*(N j+R (F j))+4) by fun_prop).mono_of_le
    fun _ => h.step _ _

theorem Regular.from_steps (h : Regular R) (hn : PolynomiallyBounded N)
    (hf : ∀ x : ∀ j, BitString (N j), (∀ j, x j ∈ directions (N j)) →
      Small R (fun j => diff (F j) (x j))) : Small R F := by
  choose x hx hmax using fun j => exists_max_image (directions (N j))
    (fun x => R (diff (F j) x)) (by exact ⟨_,mem_insert_self ..⟩)
  have hm := hf x hx
  unfold Small at *
  apply (show PolynomiallyBounded (fun j => 1+N j*(R (diff (F j) (x j))+6)) by fun_prop).mono_of_le
  intro j
  apply h.integrate
  intro i
  exact hmax j _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))

theorem Regular.change (h : Regular R) (hn : PolynomiallyBounded N) (hm : PolynomiallyBounded M)
    (hf : Small R F) (φ : ∀ j, BitString (M j) → BitString (N j)) (hp : ∀ j, Linear (φ j)) :
    Small R (fun j => F j ∘ φ j) := by
  unfold Small at *
  exact (show PolynomiallyBounded (fun j => N j*(6*(M j+1)) + R (F j)) by fun_prop).mono_of_le
    fun j => h.comp _ (hp j) _

theorem Regular.fixed (h : Regular R) (hn : PolynomiallyBounded N) (hm : PolynomiallyBounded M)
    (P : ∀ j, Chart (N j) (M j)) (hf : ∀ᶠ j in atTop, (P j).Fixed (F j)) :
    Small R F ↔ Small R (fun j => F j ∘ (P j).lift) := by
  refine ⟨fun hh => h.change hn hm hh _ (fun j => (P j).up),fun hh => ?_⟩
  have hc := h.change hm hn hh _ (fun j => (P j).down)
  unfold Small at *
  apply hc.mono
  filter_upwards [hf] with j hj
  rw [hj.rep]

theorem Regular.padded (h : Regular R) (hn : PolynomiallyBounded N) (hm : PolynomiallyBounded M) :
    Small R F ↔ Small R (fun j => pad (M j) (F j)) := by
  choose P hP using fun j => front_chart (N j) (M j)
  have hu (j) : pad (M j) (F j) = F j ∘ (P j).drop := by rw [pad,hP]
  have hl (j) : (pad (M j) (F j)) ∘ (P j).lift = F j := by
    rw [hu]
    exact funext fun _ => congrArg _ (Chart.section_id ..)
  have he := h.fixed (show PolynomiallyBounded (fun j => N j + M j) by fun_prop) hn P
    (F := fun j => pad (M j) (F j)) (Eventually.of_forall fun j x y hy => by
      rw [hu]; exact congrArg (F j) hy)
  simpa only [hl] using he.symm

end Coherent.Quotients

end QGCT.Masking
