module

public import QGCT.Gap.DirectPin

/-!
# Rigidity of a hypothetical counterexample

Assume the lower bound on one fewer block. In a minimal
counterexample every block has exactly three early inputs.
On each favored slice of each block, a fixed gate with a
fixed operand must have both operands fixed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {D : BitString n → Prop} {P : Scheme D} {x y z f : Wire n} {i j : Fin n}
  {s t a b : BitString n}

variable {r : ℕ} {e : Fin (m+1) × Vertex ≃ Fin n} {d : Fin m × Vertex ≃ Fin r}
  {u : Fin (m+1)} {p : Row}

def FullLower (d : Fin m × Vertex ≃ Fin r) :=
  ∀ {D : BitString r → Prop}, ∀ Q : Scheme D, Q.Used (readout d) → 11*m ≤ Q.gates.card + 1

def SlicesClean {I : Type} (e : I × Vertex ≃ Fin n) (P : Scheme D) (L : I → Vertex) :=
  ∀ i p, Favored (L i) p → ∀ z ∈ P.gates, ∀ x ∈ P.args z, ∀ y ∈ P.args z,
    Fixed e i p z → Fixed e i p x → Fixed e i p y

theorem block_size (d : Fin m × Vertex ≃ Fin r) : r = m*7 := by
  simpa [Vertex] using (Fintype.card_congr d).symm

variable {C : Carriers P (readout e)}

theorem cold_budget (C : Carriers P (readout e)) (ht : P.Used (readout e))
    (d : Fin m × Vertex ≃ Fin r) (hp : seven p = false)
    (hx : ∀ x ∈ localForks C u, Fixed e u p x) :
    (earlySet C u).card ≤ ∑ x ∈ coldSet (pin e d u p) P, P.excess x := by
  rw [← local_count C ht u]
  have hs : localForks C u ⊆ coldSet (pin e d u p) P := fun x hh =>
    mem_filter.mpr ⟨(Net.mem_forks.mp (local_forks C ht u hh)).1,(cold_pin d hp).mpr (hx x hh)⟩
  apply le_trans _ (sum_le_sum_of_subset (f:=P.excess) hs)
  simpa using sum_le_sum (s:=localForks C u) (fun x hx =>
    Net.fork_excess (local_forks C ht u hx))

variable [Nonempty (Fin m)]

theorem cheap_slice (C : Carriers P (readout e)) (ht : P.Used (readout e))
    (h : FullLower d) (hc : P.gates.card + 1 < 11*(m+1)) (hp : seven p = false)
    (hx : ∀ x ∈ localForks C u, Fixed e u p x) :
    earlySet C u = selectors ∧ losses (pin e d u p) P = 0 := by
  obtain ⟨Q,hQ,hb⟩ := pinned d ht u hp
  have hl := h _ hQ
  have hv := cold_budget C ht d hp hx
  have hn := block_size e
  have hr := block_size d
  have he := at_least_three C ht.toTrimmed u
  exact ⟨early_cover ht.toTrimmed _ (by omega),by omega⟩

theorem cheap_clean (ht : P.Used (readout e)) (h : FullLower d)
    (hc : P.gates.card + 1 < 11*(m+1)) :
    ∃ L, SlicesClean e P L ∧ ∀ u, L u ∈ selectors := by
  obtain ⟨C⟩ := carriers ht
  choose L hL using exists_latest C
  refine ⟨L,?_,fun u => (hL u).1⟩
  intro u p hp z hz x hx y hy hf ha
  have he := (cheap_slice C ht h hc (u:=u) (p:=ground 7) seven_zero
    (local_zero C ht u)).1
  have hb := (cheap_slice C ht h hc hp.1 (local_favored ht he (hL u) hp)).2
  exact (cold_pin d hp.1).mp (lossless hb hz hx hy ((cold_pin d hp.1).mpr hf)
    ((cold_pin d hp.1).mpr ha))

end QGCT.Gap.PairTests
