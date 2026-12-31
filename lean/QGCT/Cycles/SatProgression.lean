module

public import QGCT.Cycles.SatDegree
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime

/-!
# A full arithmetic progression of failed markers for each fixed machine

The Ladner catalog reads least significant bits first. Appending any
suffix to a delimited code revisits its machine at an exact dyadic stride.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Degree

open Cslib.Complexity.UniformDiagonalization
open _root_.Turing Turing.MultiTapeTM.Universal

variable {d m : ℕ} {A B D : Description}

theorem index_cons (b : Bool) (w : List Bool) :
    Ladner.index (b::w) = 2*Ladner.index w+1+b.toNat := by
  have := Nat.foldr_bit_one_ne_zero w
  rw [Ladner.index,Ladner.index,List.foldr_cons,Nat.bit_val]
  omega

theorem index_append (u v : List Bool) :
    Ladner.index (u ++ v) = Ladner.index u + 2^u.length * Ladner.index v := by
  induction u with
  | nil => simp [Ladner.index]
  | cons b u ih =>
    rw [List.cons_append,index_cons,index_cons,ih,List.length_cons,pow_succ]
    ring

def code (q : Desc) := delimit (eDesc q)

def slot (q : Desc) (j : ℕ) := Ladner.index (code q) + 2^(code q).length * j

theorem slot_ge (q : Desc) (j : ℕ) : j ≤ slot q j :=
  (Nat.le_mul_of_pos_left j (show 0 < 2^(code q).length by positivity)).trans
    (Nat.le_add_left ..)

theorem slot_desc (q : Desc) (j : ℕ) :
    decodeDesc (undelimit (Ladner.word (slot q j))) = q := by
  have he : Ladner.index (code q ++ Ladner.word j) = slot q j := by
    rw [index_append,Ladner.index_word]
    rfl
  rw [← he,Ladner.word_index]
  exact decodeDesc_undelimit_delimit_append _ _

theorem slot_limited (q : Desc) {j : ℕ} (hj : d+1 ≤ j) (x : List Bool) :
    limited d (slot q j) x =
      decide (universal (q,x.map eBit,(2*x.length+2)^(d+1)) = ([eBit true],true)) := by
  have hle := Nat.pow_le_pow_right (n := 2*x.length+2) (by omega) (hj.trans (slot_ge q j))
  simp only [limited,pIndexedCap,Ladner.capPow,min_eq_right hle,Ladner.runIndexed,slot_desc]

theorem eventual_clock {a b : ℕ} (d : ℕ) (hn : a+b ≤ n) :
    a*n^d+b ≤ (2*n+2)^(d+1) := by
  calc
    _ ≤ a*(2*n+2)^d+b*(2*n+2)^d :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        (Nat.le_mul_of_pos_right _ (by positivity))
    _ ≤ _ := by
      rw [← Nat.add_mul,pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)

variable {L : Set (List Bool)}

theorem fixed_machine (hL : L ∈ DTIME encBits (· ^ d)) :
    ∃ (q : Desc) (N : ℕ), ∀ j ≥ N, ∀ x : List Bool, N ≤ x.length →
      (limited d (slot q j) x = true ↔ x ∈ L) := by
  obtain ⟨a,b,s,k,Q,hQ,M,hM⟩ := mem_DTIME_iff_exists_space.mp hL
  let _ := Fintype.ofFinite Q
  let eS : Q ↪ ℕ := (Fintype.equivFin Q).toEmbedding.trans Fin.valEmbedding
  let t (x : List Bool) := a*x.length^d+b
  have hr (x : List Bool) :
      (M.runFrom (M.initCfg x) (t x)).Halted ∧
      (M.runFrom (M.initCfg x) (t x)).output = [MultiTapeTM.indicator L x] :=
    ComputesInTimeAndSpace.runFrom_of_le (hM x) le_rfl
  refine ⟨desc eS eBit M,max (d+1) (a+b),?_⟩
  intro j hj x hx
  have ht : t x ≤ (2*x.length+2)^(d+1) := eventual_clock d (le_trans (le_max_right ..) hx)
  rw [slot_limited _ ((le_max_left ..).trans hj),decide_eq_true_eq,
    Ladner.universal_desc_of_halted eS M hr ht]
  by_cases he : x ∈ L <;> simp [MultiTapeTM.indicator,he,eBit.injective.eq_iff]

variable (P : Mark A B)

theorem disagreement (hD : disagrees P D d m) (hm : 4 ≤ m)
    (hL : L ∈ DTIME encBits (· ^ d)) :
    ∃ (q : Desc) (N : ℕ), ∀ j ≥ N,
      (test P m (slot q j) ∈ D.language ↔ test P m (slot q j) ∉ L) := by
  obtain ⟨q,N,hs⟩ := fixed_machine hL
  refine ⟨q,N,fun j hj => ?_⟩
  have hl : N ≤ (test P m (slot q j)).length := by
    rw [test,P.length _ (by omega)]
    have := slot_ge q j
    omega
  rw [hD,← hs j hj _ hl]
  simp

theorem outside (hD : disagrees P D d m) (hm : 4 ≤ m) :
    D.language ∉ DTIME encBits (· ^ d) := by
  intro h
  obtain ⟨q,N,hq⟩ := disagreement P hD hm h
  exact iff_not_self (hq N le_rfl)

theorem divergence (hD : disagrees P D d m) (hm : 4 ≤ m) (K : Type*) [Field K] :
    QGCT.Catalog.Split.UniformCost.Diverges K D.language (· ^ d) := by
  exact (QGCT.Catalog.Split.UniformCost.degree K (L := D.language) d).mpr
    fun h => outside P hD hm h.time

end Degree

end PrefixGeometry

end QGCT.Cycles
