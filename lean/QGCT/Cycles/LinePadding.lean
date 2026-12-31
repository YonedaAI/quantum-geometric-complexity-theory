module

public import QGCT.Cycles.LineRate

/-!
# Padding all internal bonds without altering the scalar tensor

An invalid enlarged label is killed at its source. This rule is local,
including on self-loops. It permits a realization on power-of-two bond
dimensions while preserving the rounded price.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset
open scoped Classical

namespace QGCT.Cycles

namespace Line
open QGCT.TensorPricing

variable {n m k : ℕ} {K : Type*} [Field K] {F : List Bool → K}

namespace Diagram

variable {V E : Type*} (G : Diagram V E K n) (d : E → ℕ)

def valid (v : V) (s : (e : E) → Fin (d e)) :=
  ∀ e, G.src e = v → (s e).val < G.dim e

def project (s : (e : E) → Fin (d e)) (e : E) : Fin (G.dim e) :=
  if h : (s e).val < G.dim e then ⟨_,h⟩ else ⟨0,G.positive e⟩

variable (h : ∀ e, G.dim e ≤ d e)

def enlarge (s : (e : E) → Fin (G.dim e)) (e : E) : Fin (d e) :=
  Fin.castLE (h e) (s e)

omit [Field K] in
theorem recover (s : (e : E) → Fin (G.dim e)) : G.project d (G.enlarge d h s) = s := by
  funext e
  simp [project,enlarge]

def pad : Diagram V E K n where
  root := G.root
  port := G.port
  src := G.src
  dst := G.dst
  dim := d
  positive := fun e => (G.positive e).trans_le (h e)
  node := fun v x s => if G.valid d v s then G.node v x (G.project d s) else 0
  locality := by
    intro v x y u w hx hu
    have he : G.valid d v u ↔ G.valid d v w := by
      constructor
      · intro a e he
        rw [← hu e (.inl he)]
        exact a e he
      intro a e he
      rw [hu e (.inl he)]
      exact a e he
    rw [if_congr he]
    · exact G.locality _ _ _ _ _ hx (fun e he => by unfold project;rw [hu e he])
    · rfl

variable [Fintype V] [Fintype E] [DecidableEq E]

theorem contract_pad (x : Config n) : (G.pad d h).contract x = G.contract x := by
  symm
  refine Fintype.sum_of_injective (G.enlarge d h) (Function.LeftInverse.injective
    (g := G.project d) (G.recover d h)) _ _ ?_ ?_
  · intro w hw
    have he : ∃ e, ¬ (w e).val < G.dim e := by
      by_contra! hbad
      exact hw ⟨fun e => ⟨(w e).val,hbad e⟩, rfl⟩
    obtain ⟨e,he⟩ := he
    exact prod_eq_zero (mem_univ (G.src e)) (ite_eq_right (fun h => he (h e rfl)))
  intro s
  refine prod_congr rfl (fun v _ => ?_)
  have hv : G.valid d v (G.enlarge d h s) := fun e _ => (s e).isLt
  exact (ite_eq_left hv).trans (congrArg (G.node v x) (G.recover d h s)) |>.symm

def rounded (e : E) := 2 ^ Nat.clog 2 (G.dim e)

def binary := G.pad G.rounded (fun _ => Nat.le_pow_clog (by decide) _)

theorem binary_realizes (hf : G.realizes F) : G.binary.realizes F :=
  fun x => (G.contract_pad _ _ x).trans (hf x)

omit [Fintype V] [DecidableEq E] in
theorem binary_cost {P : Type*} [PseudoMetricSpace P] (p : V → P) :
    G.binary.cost logRate p = G.cost wholeRate p := by
  unfold cost Network.weightedLength
  refine sum_congr rfl fun e _ => ?_
  exact congrArg (dist (p (G.src e)) (p (G.dst e)) * ·)
    (logRate_calibrated (Nat.clog 2 (G.dim e)))

end Diagram


end Line

end QGCT.Cycles
