module

public import QGCT.Quantum.EscapeCollision
public import QGCT.Quantum.RoutingSharp

/-!
# A width obstruction for monotone regions in unrestricted Hamiltonian circuits

The region can branch and reconverge arbitrarily. The exterior can include negation and unrestricted reuse. The bound is on distinct labels at the boundary as well as boundary gates.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

namespace Barrier

variable (D : Barrier C i P B)

lemma label_count : D.labels.card ≤ B.card+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

/-- Every region as above whose controlled exits are the only way
for an off-diagonal bit to reach the output needs at least m−2 exits. -/
theorem width (hi : i ∈ arcInputs m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ho : C.outputs 0 = .gate g) (hg : g ∉ P) :
    m ≤ D.labels.card + 1 := by
  by_contra hn
  obtain ⟨π,ha⟩ := Routing.full (S := D.labels) (by omega) (mem_insert_self _ _) hi
  let z := Cslib.ForMathlib.Equiv.Perm.matrixBits π
  obtain ⟨x,y,hx,hy,ext,eq⟩ := D.collision z
  have he (x : BitString (m*m)) (e : ∀ j ∉ D.labels, x j = z j) :
      sig C g x = x i := by
    have hm : mix D.labels x z = x := by
      funext j
      by_cases hj : j ∈ D.labels
      · simp [mix,hj]
      simp [mix,hj,e j hj]
    have h : traceAt C x (C.outputs 0) = directedHamiltonian m x := congrFun (hc x) 0
    have hv := ha.read (Routing.separates m) x
    change directedHamiltonian m (mix D.labels x z) = _ at hv
    rw [hm] at hv
    rw [ho] at h
    exact h.trans hv
  have ex := he x (fun j hj => (ext j hj).1)
  have ey := he y (fun j hj => (ext j hj).2)
  exact Bool.false_ne_true ((ex.trans hx).symm.trans ((eq g hg).trans (ey.trans hy)))

include D in
theorem exits (hi : i ∈ arcInputs m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ho : C.outputs 0 = .gate g) (hg : g ∉ P) :
    m ≤ B.card+2 := by
  have := D.width hi hc ho hg
  have := D.label_count
  omega

end Barrier

end QGCT.Quantum.Escape
