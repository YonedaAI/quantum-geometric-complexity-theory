module

public import QGCT.Quantum.SatReuseGraph

/-!
# Disjoint eigenvectors and complete loss after one reused gate
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n k m : ℕ} {C : Circuit signature n 1}

variable (h : 3*m ≤ k)

/-- All single flips of the initial m bits. The tag is preserved. -/
def graph := translated (tag h) (mask h) (fun _ => 1)

theorem answers : Residual (graph h) (tag h) (parity (k+1)) := (packing h).residual _

theorem separates (j : Fin m) : Residual (graph h) (tag h) (fun x => checks h x j) := by
  refine ⟨(answers h).toCapacity,(answers h).same,fun x y hw eq => ?_⟩
  apply hw
  unfold graph translated
  refine sum_eq_zero fun i _ => ite_eq_right fun ht => ?_
  have hh := eq.trans (congrArg (fun z => checks h z j) ht.1)
  rw [check_shift] at hh
  simp at hh

theorem once (j : Fin m) :
    SatConditional.keep (graph h) (fun x => checks h x j) = fun _ _ => 0 := by
  funext x y
  unfold SatConditional.keep
  split
  · rename_i he
    exact by_contra fun hn => (separates h j).opposite x y hn he
  rfl

/-- The full space of tag-dependent functions has eigenvalue m. -/
theorem eigen (f : BitString m → ℝ) (x : BitString (k+1)) :
    (∑ y, graph h x y * f (tag h y)) = m * f (tag h x) := by
  have ht := translated_sum (tag h) (mask h) (fun _ => 1) x (f ∘ tag h)
  simpa [graph,tag_shift] using ht

lemma nonzero {f : BitString m → ℝ} (hf : ∃ t, f t ≠ 0) :
    0 < energy (f ∘ tag h) univ := by
  obtain ⟨t,ht⟩ := hf
  obtain ⟨x,_,hx,_⟩ := sample_exists h 0 t false
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨x,mem_univ _,
    sq_pos_of_ne_zero (by simpa [hx] using ht : (f ∘ tag h) x ≠ 0)⟩

theorem price {f : BitString m → ℝ} (hf : ∃ t, f t ≠ 0) :
    quotient (graph h) (f ∘ tag h) = m := by
  rw [quotient,div_eq_iff (nonzero h hf).ne',mass,energy,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hh := eigen h (fun t => f (tag h x) * f t) x
  simpa only [Function.comp_apply,scaleBy,sq] using hh

def packet (z : BitString m) : BitString (k+1) → ℝ :=
  (fun t => if t = z then 1 else 0) ∘ tag h

theorem packet_price (z : BitString m) : quotient (graph h) (packet h z) = m :=
  price h ⟨z,by simp⟩

theorem packet_disjoint {z z' : BitString m} (hz : z ≠ z') (x : BitString (k+1)) :
    packet h z x * packet h z' x = 0 := by
  by_cases hx : tag h x = z
  · simp [packet,hx,hz]
  simp [packet,hx]


end QGCT.Quantum.SatReuse
