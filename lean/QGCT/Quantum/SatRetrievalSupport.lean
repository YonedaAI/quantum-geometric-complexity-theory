module

public import QGCT.Quantum.SatRetrievalCube

/-!
# Shattering in the presence of arbitrary extra public data
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatRetrieval

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type} {ρ : BitString n → K}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

/-- Each free public value allows at most 2^b additional helper labels.
The helper can be an arbitrary nonlinear function of the input. -/
def Budget (θ : BitString n → I) (σ : BitString n → J) (b : ℕ) :=
  ∀ i, ((block θ i).image σ).card ≤ 2^b

lemma global [Fintype J] (h : Fintype.card J ≤ 2^b) : Budget θ σ b :=
  fun _ => (card_le_univ _).trans h

def fiber (θ : BitString n → I) (σ : BitString n → J) (i : I) (j : J) :=
  (block θ i).filter fun x => σ x = j

lemma in_fiber {i : I} {j : J} {x : BitString n} :
    x ∈ fiber θ σ i j ↔ θ x = i ∧ σ x = j := by simp [fiber]

lemma helper_support {ζ : BitString n → K} (hb : Budget θ σ b) (i : I)
    (h : ∀ j, ((fiber θ σ i j).image ζ).card ≤ 2^s) :
    ((block θ i).image ζ).card ≤ 2^(s+b) := by
  let H := (block θ i).image σ
  have hm : (block θ i).image ζ ⊆ H.biUnion (fun j => (fiber θ σ i j).image ζ) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_biUnion.mpr ⟨σ x,mem_image_of_mem _ hx,
      mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)⟩
  refine ((card_le_card hm).trans card_biUnion_le).trans ?_
  refine (sum_le_sum fun j _ => h j).trans ?_
  rw [sum_const,smul_eq_mul,Nat.add_comm,pow_add]
  exact Nat.mul_le_mul_right _ (hb i)

/-- A single collection of gates taking all binary patterns while both
public values stay fixed. -/
structure Free (C : Circuit signature L 1) (e : BitString n → BitString L)
    (θ : BitString n → I) (σ : BitString n → J) where
  publicValue : I
  helper : J
  cube : Cube C e (fiber θ σ publicValue helper)

def Free.size (D : Free C e θ σ) := D.cube.gates.card

def Narrow (C : Circuit signature L 1) (e : BitString n → BitString L)
    (θ : BitString n → I) (σ : BitString n → J) (t q : ℕ) :=
  ∀ i j, 2*(variableGates C e (fiber θ σ i j)).card ≤ t*2^q

lemma narrow_shared (h : 2*(shared C).card ≤ t*2^q) : Narrow C e θ σ t q :=
  fun _ _ => (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))).trans h

variable [Fintype I]

lemma covered (hb : Budget θ σ b) {ζ : BitString n → K}
    (hs : ∀ i j, ∃ U : Finset K, U.card ≤ 2^s ∧ ∀ x ∈ fiber θ σ i j, ζ x ∈ U) :
    conditional ζ θ ≤ (↑(s+b):ℝ) := by
  refine conditional_support (m:=s+b) (fun i => helper_support (s:=s) hb i (fun j => ?_))
  obtain ⟨U,hu,he⟩ := hs i j
  exact (card_le_card (image_subset_iff.mpr he)).trans hu

lemma cap (hb : Budget θ σ b) (hn : Narrow C e θ σ t q)
    (hc : ∀ D : Free C e θ σ, q*D.size ≤ t) :
    conditional (record C e (signals C)) θ ≤ (↑(2*t+b):ℝ) := by
  refine covered (s:=2*t) hb fun i j => ?_
  exact ⟨(fiber θ σ i j).image (record C e (signals C)),local_support
    (hn i j) (fun D => hc ⟨i,j,D⟩),fun x hx => mem_image_of_mem _ hx⟩

theorem extract (hb : Budget θ σ b) (hn : Narrow C e θ σ t q)
    (hc : (↑(2*t+b):ℝ) < conditional (record C e (signals C)) θ) :
    ∃ D : Free C e θ σ, t < q*D.size := by
  by_contra! h
  exact hc.not_ge (cap hb hn h)


end QGCT.Quantum.SatRetrieval
