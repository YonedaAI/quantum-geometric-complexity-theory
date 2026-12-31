module

public import QGCT.Invariants.Prefix
public import QGCT.Invariants.Observable

/-!
# Exact least degree of a simultaneous conjugation invariant
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset MvPolynomial

namespace QGCT.Invariants

open QGCT.Marked

variable {W : Type*} [Fintype W] [DecidableEq W] {n d : ℕ} [NeZero n]
  {U V : Operator W} {v w : W → ℂ}

def degrees (A B C D : Operator W) : Set ℕ :=
  {i | ∃ f : Form W, Invariant f ∧ f.totalDegree = i ∧ measure A B f ≠ measure C D f}

omit [NeZero n] in
theorem reads (U : Operator W) (v : W → ℂ) (d : ℕ) :
    measure U (reflection v) (sensory W d) = listValues U v d := by
  rw [decode,joint_eq]
  rfl

theorem agree (h : Fintype.card W = n) (hv : Cyclic U v n) (hw : Cyclic V w n) :
    (∀ k, k < d → listValues U v k = listValues V w k) ↔
      ∀ f : Form W, Invariant f → f.totalDegree ≤ d →
        measure U (reflection v) f = measure V (reflection w) f := by
  constructor
  · intro he f hf hd
    exact Invariant.initial (Fintype.equivFinOfCardEq h) hf hd hv hw he
  intro he k hk
  have hm := he (sensory W k) (invariant k) ((sensory_degree k).trans hk)
  rwa [reads,reads] at hm

theorem exact_degree (h : Fintype.card W = n) (hv : Cyclic U v n) (hw : Cyclic V w n)
    (he : ∀ k, k < d → listValues U v k = listValues V w k)
    (hn : listValues U v d ≠ listValues V w d) :
    IsLeast (degrees U (reflection v) V (reflection w)) (d+1) ∧
      (sensory W d).totalDegree = d+1 := by
  have hl : d+1 ∈ lowerBounds (degrees U (reflection v) V (reflection w)) := by
    rintro _ ⟨f,hf,rfl,hs⟩
    exact Nat.lt_of_not_ge fun hd => hs ((agree h hv hw).mp he f hf hd)
  have hm : (sensory W d).totalDegree ∈ degrees U (reflection v) V (reflection w) := by
    refine ⟨_,invariant d,rfl,?_⟩
    rwa [reads,reads]
  have hd := le_antisymm (sensory_degree d) (hl hm)
  exact ⟨⟨hd ▸ hm,hl⟩,hd⟩

end QGCT.Invariants
