module

public import QGCT.Intersection.Rank
public import QGCT.Separation.Prices

/-!
# Exact shared-circuit costs as complementary measurement ranks
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Encoding Cslib.Complexity

variable {n b : ℕ}

def complement (p : Pool n → ℕ) (A : Pool n) := p Set.univ - p Aᶜ

theorem complement_mono {p : Pool n → ℕ} (hm : Monotone p) :
    Monotone (complement p) :=
  fun _ _ h => Nat.sub_le_sub_left (hm (Set.compl_subset_compl.mpr h)) _

theorem complement_top {p : Pool n → ℕ} (hm : Monotone p) (hf : p (inputs n) = 0) :
    complement p Set.univ = p Set.univ := by
  have h : p ∅ = 0 := Nat.eq_zero_of_le_zero ((hm (Set.empty_subset _)).trans hf.le)
  simp [complement,h]

abbrev Device (p : Pool n → ℕ) :=
  Stack (Space (BooleanFunction n)) (complement p Set.univ)

def measure (p : Pool n → ℕ) (hm : Monotone p) :
    ProjectiveLift (BooleanFunction n) ℝ (Device p) sharp :=
  (standard (BooleanFunction n)).lift (complement_mono hm)

theorem measure_rank (p : Pool n → ℕ) (hm : Monotone p) (s : Pool n) :
    (measure p hm).rank s = complement p s :=
  (standard _).rank _ s

theorem empty (p : Pool n → ℕ) (hm : Monotone p) :
    (measure p hm).rank ∅ = 0 := by simp [measure_rank,complement]

theorem charges (p : Pool n → ℕ) (hm : Monotone p) (hf : p (inputs n) = 0) :
    (measure p hm).charge = p := by
  funext s
  rw [ProjectiveLift.charge,measure_rank,measure_rank,complement_top hm hf,complement,compl_compl]
  exact Nat.sub_sub_self (hm (Set.subset_univ _))

theorem submodular (p : SubmodPrice n b) :
    Contextual.Realizes (measure p.value p.mono) p := by
  intro s
  rw [measure_rank,measure_rank,complement_top p.mono p.free,complement,compl_compl]
  exact Nat.add_sub_of_le (p.mono (Set.subset_univ _))

abbrev universal (n : ℕ) := measure (optimalPrice n).value (optimalPrice n).mono

theorem all_pools (s : Pool n) : (universal n).charge s = poolCost s := by
  rw [universal,charges _ _ (optimalPrice n).free]
  rfl

theorem all_targets (f : BooleanFunction n) :
    (universal n).charge {f} = complexity interpretation (single f) := by
  rw [all_pools]
  exact optimalPrice_singleton f

theorem nonuniform (L : Language Bool) :
    L ∈ PPolyOn encBits ↔ PolynomiallyBounded (fun n => (universal n).charge {L.slice n}) := by
  simp only [all_targets, mem_PPolyOn_encBits_iff,mem_PPoly]

theorem separation :
    (∃ L : Language Bool, L ∈ NP encBits ∧ ¬ PolynomiallyBounded (fun n => (universal n).charge {L.slice n})) ↔
      ¬ NP encBits ⊆ PPolyOn encBits := by
  simp only [← nonuniform, Set.not_subset]
  rfl
end QGCT.Intersection
