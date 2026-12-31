module

public import QGCT.Quantum.BridgeRelay
public import QGCT.Quantum.IndexMatching

/-!
# Moving program coordinates one at a time

The data occupy a square X. For each mode the graph reads a given
function of those data. Changes of mode may affect only addresses
in L or positions still to be moved in R. A backup row independent
of both data and mode is retained for the next step.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm Cslib QGCT.BooleanSemantics QGCT.Quantum.Switch

namespace QGCT.Quantum.Bridge

variable {m : ℕ} {J : Type} {D X : Finset (Fin m)} {p a b u w v : Fin m}
    {R : Finset (Arc m)} {L : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}

structure Device (D X : Finset (Fin m)) (p : Fin m) (R : Finset (Arc m))
    (L : Finset (Fin (m*m))) (read : J → BitString (m*m) → Bool) where
  graph : J → BitString (m*m) → Graph m
  sub : X ⊆ D
  backup : p ∈ D
  clean : p ∉ X
  spans : ∀ s x, Spans D (graph s x) ↔ read s x = true
  data : ∀ s x i j, i ∈ X → j ∈ X → (graph s x i j ↔ x (edge i j) = true)
  constant : ∀ s t x y j, j ∈ D → (graph s x p j ↔ graph t y p j)
  input : ∀ s x y i j, i ∈ D → j ∈ D → (i ∈ X → j ∈ X → x (edge i j) = y (edge i j)) →
    (graph s x i j ↔ graph s y i j)
  program : ∀ s t x i j, i ∈ D → j ∈ D → (i,j) ∉ R → edge i j ∉ L →
    (graph s x i j ↔ graph t x i j)

namespace Device

private lemma transfer {G H : Graph m} {i j : Fin m} (ha : a ∈ D)
    (hu : u ∉ D) (hp : p ∈ D) (hi' : i ∈ zone D u w v)
    (h₁ : j ∈ D → (G p j ↔ H p j))
    (h₂ : i ∈ D → j ∈ D → (i,j) ≠ (a,b) → (G i j ↔ H i j))
    (h₃ : i = u → j = w → (G a b ↔ H a b)) :
    relay D G p a b u w v i j ↔ relay D H p a b u w v i j := by
  unfold relay
  by_cases hi : i ∈ D
  · grind
  have he : i ≠ a := (ne_of_mem_of_not_mem ha hi).symm
  have he' : i ≠ p := (ne_of_mem_of_not_mem hp hi).symm
  by_cases h : i = u
  · grind
  simp only [zone,mem_insert] at hi'
  grind

def relocate (A : Device D X p (insert (a,b) R) L read) (h : Ports D p a b u w v)
    (he : edge u w ∈ L) (hn : ¬(a ∈ X ∧ b ∈ X)) : Device (zone D u w v) X p R L read where
  graph s x := relay D (A.graph s x) p a b u w v
  sub := A.sub.trans ((subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _)))
  backup := by simp [zone,A.backup]
  clean := A.clean
  spans s x := h.spans.trans (A.spans s x)
  data s x i j hi hj := by
    have hi' := A.sub hi
    have hj' := A.sub hj
    have hu := h.first
    have hv := h.last
    have hw := h.middle
    have hc := A.clean
    have hh := A.data s x _ _ hi hj
    unfold relay
    grind
  constant s t x y j hj := by
    have hne := h.separate.symm
    have hh := A.constant s t x y j
    unfold relay
    grind
  input s x y i j hi hj hxy := by
    apply transfer h.source h.first h.backup hi (A.constant s s x y j)
    · exact fun hi hj _ => A.input s x y i j hi hj hxy
    exact fun _ _ => A.input s x y a b h.source h.target (fun ha hb => (hn ⟨ha,hb⟩).elim)
  program s t x i j hi hj hn' hl := by
    apply transfer h.source h.first h.backup hi (A.constant s t x x j)
    · intro hi hj hh
      exact A.program s t x i j hi hj (by simp [hh,hn']) hl
    intro hu hw
    exact (hl (by rw [hu,hw];exact he)).elim

end Device
end QGCT.Quantum.Bridge
