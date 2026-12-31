module

public import QGCT.Quantum.SatReuseRisk

/-!
# A cubic overcharge on linearly sized circuits on the projected SAT table
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n k m : ℕ} {C : Circuit signature n 1}

variable {L : ℕ} {e : BitString (k+1) → BitString L}

/-- A certificate for a circuit optimal on the promise e. It includes
the internal gates, the joint distribution and the pair witnesses. -/
structure Example (e : BitString (k+1) → BitString L) (m : ℕ) where
  circuit : Circuit signature L 1
  alive : circuit.NoDeadGates
  correct : response circuit e = parity (k+1)
  size : circuit.size = 4*k
  binary : circuit.program.cost binaryCost = 3*k
  minimal : ∀ D : Circuit signature L 1, response D e = parity (k+1) →
    circuit.program.cost binaryCost ≤ D.program.cost binaryCost
  family : Family circuit e m

/-- The circuit reads the original length-L input. It agrees with
the specified Boolean function on the image of e. -/
theorem realization (h : 3*m ≤ k) (hp : Projection e) {g : BooleanFunction L}
    (he : ∀ x, g (e x) = parity (k+1) x) : Nonempty (Example e m) := by
  obtain ⟨a,ha⟩ := selectors hp he
  obtain ⟨F⟩ := mapped_family h ha
  let C := (chain k).mapInputs a
  have hs : C.program.cost binaryCost = 3*k :=
    (mapped_cost a _).trans (current_cost k.lt_succ_self)
  have hl : Live C.program (C.outputs 0) := (current_live k.lt_succ_self).mapped a
  exact ⟨⟨C,Live.no_dead hl,mapped_chain ha,rfl,hs,fun D hD =>
    hs.le.trans (projection_lower hp hD),F⟩⟩

/-- Every long SAT table has such a dense promise, and the same
construction works for every other parity projection of that width.
This imposes a limit on lower bounds using just this restriction. -/
theorem sat_limits (hl : 52000 ≤ L) :
    ∃ (k m : ℕ) (e : BitString (k+1) → BitString L),
      0 < m ∧ 3*m ≤ k ∧ k < 3*m+3 ∧ 3000*(k+1)+740 ≤ L ∧ L ≤ 13000*(k+1) ∧ L ≤ 78000*m ∧
      Projection e ∧ (∀ x, Table L (e x) = parity (k+1) x) ∧ Nonempty (Example e m) := by
  obtain ⟨b,hb,hL,hn⟩ := SatFlow.scale (show 6740 ≤ L by omega)
  obtain ⟨e,hp,he⟩ := embed_at hb hL
  generalize Count b = n at hL hn e hp he
  cases n with
  | zero => omega
  | succ k =>
    exact ⟨k,k/3,e,by omega,by omega,by omega,hL,hn,by omega,hp,he,
      realization (g:=Table L) (by omega) hp he⟩

/-- The strongest possible binary charge from this one projection
also holds for arbitrary DAGs computing the unrestricted SAT table. -/
theorem sat_binary (hl : 6740 ≤ L) {D : Circuit signature L 1} (hd : ComputesSAT D) :
    3 * L ≤ 13000 * (D.program.cost binaryCost + 3) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection hl
  have ht := projection_lower hp (hd.response_eq he)
  omega

/-- Even a sign-definite family of unit-capacity tests, disjoint both
in its pair supports and in its unit vectors, gives no linear charge
without conditioning on earlier shared values. -/
theorem unbounded (a : ℕ) :
    ∃ (n m : ℕ) (D : Circuit signature (n+1) 1) (F : Family D id m),
      D.Computes interpretation (single (parity (n+1))) ∧ D.NoDeadGates ∧
      D.program.cost binaryCost = 3*n ∧ D.size = 4*n ∧
      (a:ℝ) * D.size < ∑ i, quotient (F.W i) (F.p i) ^ 2 := by
  let m := 12*a+1
  obtain ⟨F⟩ := mapped_family (L:=3*m+1) (e:=id) (a:=id) (le_refl (3*m)) (fun _ => rfl)
  rw [Circuit.mapInputs_id] at F
  refine ⟨3*m,m,chain (3*m),F,chain_computes _,Live.no_dead (current_live _),
    current_cost _,rfl,?_⟩
  rw [F.cubic]
  change (a:ℝ) * ((4*(3*m):ℕ):ℝ) < m^3
  have hm : 12*a < m^2 := by unfold m;nlinarith
  have ht : a * (4 * (3*m)) < m^3 := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right hm (show 0 < m by unfold m;omega)]
  exact_mod_cast ht


end QGCT.Quantum.SatReuse
