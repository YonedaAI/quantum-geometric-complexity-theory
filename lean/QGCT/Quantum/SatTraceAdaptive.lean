module

public import QGCT.Quantum.SatTraceSemantic

/-!
# Point-dependent balanced certificates in the full binary SAT table
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {L : ℕ} {K : Type} [Field K]

/-- Accepted rows may each choose a different balanced split and a test
from a common linear space. The test certifies only on accepted endpoints. -/
def Adaptive (f : BooleanFunction L) (W : Finset (Fin L))
    (V : Submodule K (BitString L → K)) :=
  ∀ x, f x = true → ∃ D, Splits W D ∧ ∃ g ∈ V, g x ≠ 0 ∧
    ∀ y, f y = true → g y ≠ 0 → f (BooleanSemantics.mix D y x) = true

def restrict (p : Program signature n k) :
    (BitString (width p) → K) →ₗ[K] (BitString n → K) where
  toFun g x := g (word p (trace p x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Agrees (p : Program signature n k) (f : BooleanFunction (width p)) :=
  ∀ s, f (word p s) = true ↔ Accepts p s

/-- Exponential dimension after restriction. Even agreement with SAT just
on this subcube suffices. The restriction of the test space to accepted trace words must be large. -/
theorem adaptive_local (h : Overlap p) (hd : 3*d ≤ n)
    {V : Submodule K (BitString (width p) → K)}
    {f : BooleanFunction (width p)} (ha : Agrees p f) (hv : Adaptive f (marked p) V) :
    2^d ≤ Module.finrank K (V.map (restrict p)) := by
  let U := V.map (restrict p)
  have hu : exceptional U (2^(n-d)) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨D,hD,g,hg,hx,he⟩ := hv _ ((ha _).mpr (accepts_trace p x))
    let r := restrict p g
    have hr : r ∈ U := Submodule.mem_map.mpr ⟨g,hg,rfl⟩
    refine mem_filter.mpr ⟨mem_univ _,r,hr,?_,hx⟩
    refine (card_le_card ?_).trans (crossing_card h (split_balanced hD hd) x)
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    apply (ha _).mp
    rw [word_mix]
    exact he _ ((ha _).mpr (accepts_trace p y)) (mem_filter.mp hy).2
  have hs := exceptional_bound U (2^(n-d))
  rw [hu,card_univ,words] at hs
  apply le_of_mul_le_mul_right _ (show 0 < 2^(n-d) by positivity)
  rw [← pow_add,Nat.add_sub_cancel' (show d ≤ n by omega)]
  exact hs

theorem adaptive_rank (h : Overlap p) (hd : 3*d ≤ n)
    {V : Submodule K (BitString (width p) → K)}
    (hv : Adaptive (Prefix.sat.language.slice (width p)) (marked p) V) :
    2^d ≤ Module.finrank K (V.map (restrict p)) :=
  adaptive_local h hd (fun _ => Iff.rfl) hv

theorem dimension (h : Overlap p) (hd : 3*d ≤ n)
    {V : Submodule K (BitString (width p) → K)}
    (hv : Adaptive (Prefix.sat.language.slice (width p)) (marked p) V) :
    2^d ≤ Module.finrank K V :=
  (adaptive_rank h hd hv).trans (Submodule.finrank_map_le _ _)

variable {C : DAG p}

lemma to_adaptive (hc : Solves p C) (hn : 2 ≤ n) (hl : LowDegree K C m) :
    Adaptive (Prefix.sat.language.slice (width p)) (marked p)
      (products K (C.program.trace interpretation) m) := by
  have he := hl (marked p) (by rw [card_marked];exact hn)
  unfold Solves Circuit.Computes at hc
  simp_rw [hc,single_apply] at he
  exact he

/-- A direct relation between the number of distinct computed gates and
the degree of semantic certificates in arbitrary wire coordinates. -/
theorem degree_size (h : Overlap p) (hd : 3*d ≤ n) (hn : 2 ≤ n)
    (hc : Solves p C) (hl : LowDegree K C m) :
    2^d ≤ (small (Wire (width p) C.size) m).card :=
  (dimension h hd (to_adaptive hc hn hl)).trans (products_dim _ _ _)

theorem wire_size (h : Overlap p) (hd : 3*d ≤ n) (hn : 2 ≤ n)
    (hc : Solves p C) (hl : FewWires C m) :
    2^d ≤ (small (Wire (width p) C.size) m).card :=
  degree_size h hd hn hc (hl.low ℚ)

end QGCT.Quantum.SatTrace
