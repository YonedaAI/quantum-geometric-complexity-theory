module

public import QGCT.Quantum.EchoFibers

/-!
# Recovery layers in a local constraint graph
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

variable {V I : Type}
    {u v w : V} {i j : I} {r s t h d : ℕ}
    {A B : Finset V} {S T : Finset I}

open scoped Classical

/-- Closed symmetric neighborhoods. A bounded fan-in Boolean circuit
will give this presentation even when wires are read arbitrarily often. -/
structure Venue (V : Type) (d : ℕ) where
  near : V → Finset V
  refl : ∀ v, v ∈ near v
  symm : ∀ {u v}, u ∈ near v → v ∈ near u
  bound : ∀ v, (near v).card ≤ d

namespace Venue

variable (G : Venue V d)

def ball (G : Venue V d) (v : V) : ℕ → Finset V
  | 0 => {v}
  | t+1 => (G.ball v t).biUnion G.near

lemma mono (v : V) : Monotone (G.ball v) := by
  apply monotone_nat_of_le_succ
  exact fun t u h => mem_biUnion.mpr ⟨_,h,G.refl u⟩

lemma center (v : V) (t : ℕ) : v ∈ G.ball v t := G.mono v (Nat.zero_le t) (mem_singleton_self _)

lemma card_bound (v : V) (t : ℕ) : (G.ball v t).card ≤ d^t := by
  induction t with
  | zero => simp [ball]
  | succ t ih =>
    rw [ball,pow_succ]
    apply le_trans card_biUnion_le
    have hs := sum_le_sum (s:=G.ball v t) fun w _ => G.bound w
    rw [sum_const,smul_eq_mul] at hs
    exact hs.trans (Nat.mul_le_mul_right _ ih)

lemma push (h : u ∈ G.near v) (h' : w ∈ G.ball u r) : w ∈ G.ball v (r+1) := by
  induction r generalizing w with
  | zero =>
    rw [ball] at h'
    exact mem_biUnion.mpr ⟨v,G.center _ _,by simpa [mem_singleton.mp h'] using h⟩
  | succ r ih =>
    obtain ⟨t,ht,hw⟩ := mem_biUnion.mp h'
    exact mem_biUnion.mpr ⟨t,ih ht,hw⟩

lemma reverse (h : u ∈ G.ball v r) : v ∈ G.ball u r := by
  induction r generalizing u with
  | zero => simpa only [ball,mem_singleton,eq_comm] using h
  | succ r ih =>
    obtain ⟨t,ht,hu⟩ := mem_biUnion.mp h
    exact G.push (G.symm hu) (ih ht)

def shell (v : V) (t : ℕ) := G.ball v (t+1) \ G.ball v t

lemma separate (h : s < t) (v : V) : Disjoint (G.shell v s) (G.shell v t) :=
  disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (G.mono v h (mem_sdiff.mp a).1)

lemma inside (h : s < t) (v : V) : G.shell v s ⊆ G.ball v t :=
  sdiff_subset.trans (G.mono v h)

end Venue

end QGCT.Quantum.Echo
