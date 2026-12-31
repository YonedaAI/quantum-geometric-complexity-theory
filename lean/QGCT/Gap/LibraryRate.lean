module

public import QGCT.Gap.LibraryDual

/-!
# Cost comparison after restricting the gate library

Below a fixed price threshold a single library works for all
targets. Intermediate pools may be arbitrarily different. Each
of their individual wires belongs to the same library.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

open Filter Topology

theorem below (h : ((k+1:ℕ):ℝ)*maximumPrice T < s) : maximumPrice T < s := by
  have hn : 0 ≤ maximumPrice T := by
    rw [maximumPrice_eq_rate]
    exact le_ciInf fun N => averageCost_nonneg _ _ _ _
  have hk : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
  exact (le_mul_of_one_le_left hn hk).trans_lt h

theorem Ready.eq_rate (h : Ready U s) (ht : T ⊆ U) :
    rate (allowed U) ∅ T = rate (padded U) ∅ T := by
  simp only [rate,averageCost,h.cost_eq ht]

theorem Ready.optimal (h : Ready U s) (ht : T ⊆ U) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : Local U b, (p.value T:ℝ)/b = rate (allowed U) ∅ T := by
  obtain ⟨q,hq,he,_⟩ := finite_rate h.access T
  obtain ⟨b,hb,p,hp⟩ := localize hq.feasible h.initial
  rw [h.eq_rate ht,he]
  exact ⟨b,hb,p,hp T⟩

theorem Ready.lower (h : Ready U s) (ht : T ⊆ U) :
    maximumPrice T ≤ rate (allowed U) ∅ T := by
  rw [maximumPrice_eq_rate,rate,rate]
  apply le_ciInf
  intro N
  apply le_trans (rate_le _ _ _ N)
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (cost_le (genuine (h.cost_spec ht (N+1))))) (Nat.cast_nonneg _)

theorem Ready.upper (h : Ready U s) (hp : ((k+1:ℕ):ℝ)*maximumPrice T < s) :
    (k:ℝ)*rate (allowed U) ∅ T ≤ ((k+1:ℕ):ℝ)*maximumPrice T := by
  obtain ⟨b,hb,p,he⟩ := h.optimal (h.contains (below hp))
  rw [← he]
  exact p.upper h.toGuard k hb T hp

theorem Ready.converges (h : Ready U s) (ht : T ⊆ U) :
    Tendsto (averageCost (allowed U) ∅ T) atTop (𝓝 (rate (allowed U) ∅ T)) := by
  obtain ⟨_,_,_,ht',_⟩ := finite_rate h.access T
  have he : averageCost (allowed U) ∅ T = averageCost (padded U) ∅ T := by
    funext N
    rw [averageCost,averageCost,h.cost_eq ht]
  rwa [h.eq_rate ht,he]

theorem Ready.overhead (h : Ready U s) (ht : T ⊆ U) :
    ∃ C : ℕ, ∀ N : ℕ,
      (cost (allowed U) ∅ T N:ℝ) ≤ N*rate (allowed U) ∅ T + C := by
  obtain ⟨q,_,he,_,C,hc⟩ := finite_rate h.access T
  refine ⟨C,fun N => ?_⟩
  rw [h.cost_eq ht,h.eq_rate ht,he]
  exact_mod_cast hc N

theorem Ready.certified (h : Ready U s) (ht : T ⊆ U) :
    ∃ (Z : Multiset (Pool n)) (N c : ℕ), Inside U Z ∧ 0 < N ∧
      Run (allowed U) (Z + N • {∅}) (Z + N • {T}) c ∧
      (c:ℝ) = N*rate (allowed U) ∅ T := by
  obtain ⟨q,hq,he,_⟩ := finite_rate h.access T
  obtain ⟨Z,N,c,hN,hr,hc⟩ := hq.certificate
  refine ⟨cut U Z,N,c,?_,hN,?_,?_⟩
  · intro S hs
    obtain ⟨S,_,rfl⟩ := Multiset.mem_map.mp hs
    exact Set.inter_subset_right
  · simpa [cut,Multiset.map_nsmul,Set.inter_eq_self_of_subset_left ht] using project_run hr
  rw [h.eq_rate ht,he]
  exact_mod_cast hc.symm

end QGCT.Gap.Library
