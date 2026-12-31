module

public import QGCT.Gap.DirectLocal

/-!
# Isolating one favored block

Any wire varying on one isolated block must ignore every
other isolated block. A lower bound for the one-block
promise therefore lifts to a sum of excess over disjoint
families of wires.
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

variable {I : Type} {e : I × Vertex ≃ Fin n}

variable {L : I → Vertex} {j₀ : I} {p q : Row}

def island (e : I × Vertex ≃ Fin n) (L : I → Vertex) (u : I) : Slice n 7 where
  map p := paint e u p (ground n)
  dark p := Favored (L u) p
  zero := favored_zero _
  free v := e (u,v)
  inputs := by
    intro i
    obtain ⟨⟨j,v⟩,rfl⟩ := e.surjective i
    by_cases he : j = u
    · subst j
      exact Or.inr ⟨v,rfl,fun s => by simp⟩
    exact Or.inl ⟨false,fun s => by simp [he,ground]⟩

theorem read_island (e : I × Vertex ≃ Fin n) (L : I → Vertex) (u : I) :
    readout e ∘ (island e L u).map = seven :=
  funext (fun p => paint_combined (zero_read e) u p)

@[simp] theorem paint_ground (e : I × Vertex ≃ Fin n) (u : I) :
    paint e u (ground 7) (ground n) = ground n := by
  funext i
  simp [paint,ground]

theorem paint_disjoint {u v : I} (h : u ≠ v) (e : I × Vertex ≃ Fin n) (p : Row) :
    paint e u (ground 7) (paint e v p (ground n)) = paint e v p (ground n) := by
  funext i
  obtain ⟨⟨j,w⟩,rfl⟩ := e.surjective i
  by_cases he : j = u
  · subst j
    simp [h,ground]
  simp [he]

theorem island_cold {u v : I} (h : u ≠ v) (hc : Concentrated e L u x) :
    (island e L v).Cold x := by
  intro p hp
  have hh : readout e (paint e v p (ground n)) = false :=
    (paint_combined (zero_read e) _ _).trans hp.1
  have hs := hc _ (favored_zero _) _ hh
  simpa [island,paint_disjoint h] using hs

theorem islands_disjoint (hc : SlicesClean e P L) {u v : I} (h : u ≠ v) :
    Disjoint (liveSet (island e L u) P) (liveSet (island e L v) P) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hw,hu⟩ := mem_filter.mp hx
  rcases local_dichotomy hc u hw with hh|hh
  · exact hu (fun p hp => hh p _ hp (favored_zero _) _ (zero_read e))
  exact (mem_filter.mp hy).2 (island_cold h hh)

/-- All rejected settings except those with both nonlatest
selectors true suffice for the one-block lower bound. -/
def PromiseLower :=
  ∀ l ∈ selectors, ∀ g, Fits seven (Favored l) g →
    ∀ Q : Scheme (n:=7) (fun _ => False), Q.Trimmed g → 10 ≤ Q.gates.card

theorem island_excess (hp : PromiseLower) (ht : P.Used (readout e))
    (u : I) (hl : L u ∈ selectors) :
    4 ≤ ∑ x ∈ liveSet (island e L u) P, P.excess x := by
  have he := read_island e L u
  have hd (p) (hs : (island e L u).dark p) : readout e ((island e L u).map p) = false :=
    (congrFun he p).trans hs.1
  have ha : ∃ s, readout e ((island e L u).map s) = true :=
    ⟨pair 6 3,(congrFun he _).trans (by decide)⟩
  obtain ⟨g,hg,Q,hQ,hb,_⟩ := compression _ ht hd ha
  rw [he] at hg
  have h := hp (L u) hl g hg Q hQ
  omega

theorem local_sum [Fintype I] (hp : PromiseLower) (ht : P.Used (readout e))
    (hc : SlicesClean e P L) (hl : ∀ u, L u ∈ selectors) :
    4 * Fintype.card I ≤ ∑ x ∈ P.all, P.excess x := by
  let T := fun u => liveSet (island e L u) P
  have hd : ((univ : Finset I) : Set I).PairwiseDisjoint T :=
    fun _ _ _ _ h => islands_disjoint hc h
  have hs : univ.biUnion T ⊆ P.all := biUnion_subset.mpr (fun _ _ => filter_subset _ _)
  apply le_trans _ (sum_le_sum_of_subset (f:=P.excess) hs)
  rw [sum_biUnion hd]
  simpa [T,mul_comm] using sum_le_sum (s:=univ) (fun u _ => island_excess hp ht u (hl u))

end QGCT.Gap.PairTests
