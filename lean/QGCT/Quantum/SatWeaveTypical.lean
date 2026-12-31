module

public import QGCT.Quantum.SatWeaveFrequency

/-!
# Exponential confidence for conditional formula complexity at shared gate occurrences
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

variable {Ω : Type} {μ : Gauge Ω} {s : ℕ} {f : Signal Ω}

open QGCT.Quantum.Unbranched

namespace Test

variable {C : Circuit signature L 1} (T : Test L)
    {γ q : ℕ} {H : Finset (BooleanFunction T.b)}

def costlyGates (C : Circuit signature L 1) (γ : ℕ) (h : BooleanFunction T.b) :=
  (shared C).filter fun g => L^2 ≤
    priceFactor * (Nat.log 2 L)^4 * scale γ * complexity C T.e h g

lemma high_subset (C : Circuit signature L 1) (γ : ℕ) (h : BooleanFunction T.b) :
    T.high C γ h ⊆ T.costlyGates C γ h := by
  intro g hg
  obtain ⟨hp,hc⟩ := (mem_filter.mp hg).2
  refine mem_filter.mpr ⟨(mem_shared g).mpr ?_,?_⟩
  · unfold extra at hp
    omega
  rw [Nat.mul_assoc _ (scale γ)]
  exact (cap_bound T.large T.fit T.dense).trans (Nat.mul_le_mul_left _ hc)

def exceptions (C : Circuit signature L 1) (γ q : ℕ) :=
  univ.filter fun h : BooleanFunction T.b =>
    104000 * q * massAt C (T.costlyGates C γ h) ≤ L

lemma exceptions_small (hc : ComputesSAT C)
    (hg : 2*C.size+1 ≤ γ*2^T.b) (hu : scale γ ≤ cap T.b)
    (hq : 1024 ≤ q) (ht : 8*γ ≤ 2^q) :
    (T.exceptions C γ q).card * 2^(2*T.eighth) ≤
      Fintype.card (BooleanFunction T.b) := by
  have he : T.exceptions C γ q ⊆ T.rare C γ q := by
    intro h hh
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hi : massAt C (T.high C γ h) ≤ massAt C (T.costlyGates C γ h) :=
      sum_le_sum_of_subset (T.high_subset C γ h)
    have hs := ((mem_filter.mp hh).2.trans T.dense)
    rw [← T.exact_eighth, Nat.mul_assoc 104000 q] at hs
    have := Nat.mul_le_mul_left q hi
    omega
  have hi := (card_le_card he).trans (T.rare_bound hc hg hu hq ht)
  rw [function_card,← T.exact_eighth]
  exact (Nat.mul_le_mul_right _ hi).trans_eq (by rw [← pow_add];congr 1;omega)

end Test

def multiplier (a : ℕ) := (2*a+1)*13000

def weightScale (a : ℕ) := Test.scale (multiplier a)

def frequencyScale (a : ℕ) := 1024 + weightScale a

open Filter

/-- Outside a 2^(-N/4) fraction of truth tables, an actual linear-size
SAT circuit must spend linearly many extra input slots on shared gates
of individual formula complexity Ω(L²/log⁴ L), measured after setting
that one table and retaining the free block bits. -/
theorem sat_typical (a : ℕ) :
    ∀ᶠ (L : ℕ) in atTop, ∃ T : Test L,
      ∀ C : Circuit signature L 1, ComputesSAT C → C.size ≤ a*L →
      (T.exceptions C (multiplier a) (frequencyScale a)).card * 2^(2*T.eighth) ≤
        Fintype.card (BooleanFunction T.b) := by
  filter_upwards [available (weightScale a)] with L h
  obtain ⟨T,ht⟩ := h
  refine ⟨T,?_⟩
  intro C hc hg
  have hu : 2*C.size+1 ≤ multiplier a * 2^T.b := by
    have hi := hg.trans (Nat.mul_le_mul_left _ T.dense)
    have hv : 0 < 2^T.b := by positivity
    unfold multiplier
    rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  have hk : Test.scale (multiplier a) ≤ cap T.b :=
    ht.trans ((Nat.le_mul_self _).trans (by rw [← sq];exact cap_large T.large))
  refine T.exceptions_small hc hu hk (by unfold frequencyScale;omega) ?_
  exact le_trans (by unfold frequencyScale weightScale Test.scale;omega)
    (Nat.lt_two_pow_self (n:=frequencyScale a)).le

end QGCT.Quantum.SatWeave
