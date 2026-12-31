module

public import QGCT.Contextual.Marginal

/-!
# Deterministic conditioning

Minimize the cost of a background plus a fixed multiple of the largest
conditional charge. If that remaining charge is large, 24 successive
maximizers must nearly achieve additivity. We need no hypothesis on
their joint distribution, or even on whether their labels repeat.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Finset

namespace QGCT.SubmodPrice

variable {n b : ℕ} (p : SubmodPrice n b) (G T : Pool n)

def radius := G.toFinset.sup (p.singleGain T)

theorem le_radius {f} (h : f ∈ G) : p.singleGain T f ≤ p.radius G T :=
  le_sup (Set.mem_toFinset.mpr h)

theorem radius_le {r : ℕ} (h : ∀ f ∈ G, p.singleGain T f ≤ r) : p.radius G T ≤ r :=
  Finset.sup_le fun f hf => h f (Set.mem_toFinset.mp hf)

theorem attain (hG : G.Nonempty) : ∃ f ∈ G, p.singleGain T f = p.radius G T := by
  obtain ⟨g,hg⟩ := hG
  obtain ⟨f,hf,he⟩ := exists_mem_eq_sup G.toFinset ⟨g, Set.mem_toFinset.mpr hg⟩ (p.singleGain T)
  exact ⟨f, Set.mem_toFinset.mp hf, he.symm⟩

def objective := p.value T + 2304*p.radius G T

def Stationary : Prop := ∀ s : Pool n, p.objective G T ≤ p.objective G (T ∪ s)

theorem minimize :
    ∃ t, p.objective G t ≤ p.objective G T ∧ p.Stationary G t := by
  obtain ⟨t, _, h⟩ := exists_min_image univ (p.objective G) ⟨T,mem_univ _⟩
  exact ⟨t, h _ (mem_univ _), fun _ => h _ (mem_univ _)⟩

variable {p G T}

theorem Stationary.bound (h : p.Stationary G T) (s : Pool n) :
    2304*p.radius G T ≤ p.gain T s + 2304*p.radius G (T ∪ s) := by
  specialize h s
  unfold objective at h
  rw [← p.gain_eq] at h
  omega

theorem Stationary.greedy (h : p.Stationary G T) (hg : G.Nonempty) {k : ℕ} (hk : k ≤ 24) :
    ∃ z : Fin k → BooleanFunction n, Set.range z ⊆ G ∧
      2280*k*p.radius G T ≤ 2304*p.gain T (Set.range z) ∧
      p.gain T (Set.range z) ≤ k*p.radius G T := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ?_, ?_, ?_⟩
    · rintro _ ⟨i,_⟩; exact Fin.elim0 i
    · simp
    · rw [p.gain_zero (by rintro _ ⟨i,_⟩; exact Fin.elim0 i)]
      exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨z,hz,hl,hu⟩ := ih (by omega)
    let S := Set.range z
    obtain ⟨x,hx,he⟩ := p.attain G (T ∪ S) hg
    have hj : p.gain T (insert x S) = p.gain T S + p.radius G (T ∪ S) := by
      rw [← he]
      simpa only [singleGain, Set.union_singleton] using p.gain_chain T S {x}
    have hm : p.radius G (T ∪ S) ≤ p.radius G T := by
      rw [← he]
      exact (p.gain_decrease Set.subset_union_left {x}).trans (p.le_radius G T hx)
    refine ⟨Fin.cons x z, ?_⟩
    rw [Fin.range_cons]
    refine ⟨Set.insert_subset hx hz, ?_, ?_⟩
    · rw [hj]
      have hu' : p.gain T S ≤ 24*p.radius G T :=
        hu.trans (Nat.mul_le_mul_right _ (by omega))
      change 2280*k*p.radius G T ≤ 2304*p.gain T S at hl
      linarith only [hl, hu',h.bound S]
    · rw [hj,Nat.succ_mul]
      exact Nat.add_le_add hu hm

end QGCT.SubmodPrice
