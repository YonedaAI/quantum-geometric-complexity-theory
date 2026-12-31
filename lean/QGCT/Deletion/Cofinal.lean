module

public import QGCT.Deletion.Triple

/-!
# A common triple of lengths withstands every polynomial number of erasures
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

variable {F : Set Word} {n r s : ℕ} {T : Finset ℕ}

/-- All three lengths are fixed before E is revealed.
The surviving checks use no hidden answers. -/
def Avoids (F : Set Word) (n r s b : ℕ) := ∀ E : Finset Word, E.card ≤ b →
  ∃ x y z : Word, x.length = n ∧ y.length = r ∧ z.length = s ∧
    x ∉ E ∧ y ∉ E ∧ z ∉ E ∧ ∀ G, Edits F G E n → Fails G x y z

theorem Parallel.avoids (h : Parallel F n r s T) {b : ℕ} (hb : b < T.card) :
    Avoids F n r s b := by
  intro E he
  obtain ⟨j,hj,hs⟩ := clear_region T E (he.trans_lt hb)
  obtain ⟨x,y,z,hx,hn,hr,ht,hf⟩ := h _ hj
  obtain ⟨hy,hz⟩ := hf.regions hx
  obtain ⟨h1,h2⟩ := hf.lengths
  refine ⟨x,y,z,hn,hr,ht,hs x hx,hs y hy,hs z hz,fun _ hg => ?_⟩
  exact hf.congr (hg x hn.le (hs x hx)) (hg y (h1.trans hn.le) (hs y hy))
    (hg z (h2.trans hn.le) (hs z hz))

theorem parallel_lower (h : YonedaAI.UniformGoal) (hp : F ∈ P encBits) (d N : ℕ) :
    ∃ (n r s : ℕ) (T : Finset ℕ), N ≤ n ∧ r ≤ n ∧ s ≤ n ∧ (n+1)^d < T.card ∧ Parallel F n r s T := by
  obtain ⟨n,T,hn,hc,hl⟩ := large_layer h hp (2+d) N
  rw [pow_add] at hc
  obtain ⟨r,s,U,hr,hs,hu,he⟩ := hl.triples hc
  exact ⟨n,r,s,U,hn,hr,hs,hu,he⟩

theorem fixed_lengths :
    YonedaAI.UniformGoal ↔ ∀ F ∈ P encBits, ∀ d N : ℕ,
      ∃ n r s, N ≤ n ∧ r ≤ n ∧ s ≤ n ∧ Avoids F n r s ((n+1)^d) := by
  constructor
  · intro h F hp d N
    obtain ⟨n,r,s,T,hn,hr,hs,hc,ha⟩ := parallel_lower h hp d N
    exact ⟨n,r,s,hn,hr,hs,ha.avoids hc⟩
  intro h
  apply uniform_sat.mpr
  intro hp
  obtain ⟨_,_,_,_,_,_,ha⟩ := h sat.language hp 0 0
  obtain ⟨x,_,_,_,_,_,_,_,_,hh⟩ := ha ∅ (by simp)
  exact detects.mp (hh sat.language (fun _ _ _ => Iff.rfl)).detect (correct x)
end QGCT.Deletion
