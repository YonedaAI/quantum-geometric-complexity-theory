module

public import QGCT.Cycles.Elimination
public import QGCT.Cycles.Pivotal

/-!
# Quantitative comparison of rank and universal witness costs

Three costs apply to an arbitrary Boolean function after restriction
to complementary visible pairs. No consistency or monotonicity of the
function itself is assumed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Quantified

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Closure Marking
variable {n h g : ℕ}

open Masking (witnessCost)
open Certificate

/-- Minimize the sum of hidden width and verifier gates at universal threshold. -/
def vetoCost (f : BooleanFunction n) :=
  sInf (Set.range fun h => h+witnessCost h (2^h) f)

/-- A fixed normalized pool works over every field. -/
def UniversalRows (f : BooleanFunction n) (r : ℕ) :=
  ∃ (b : ℕ) (E : Form (Fin (n+n)) (Fin r)) (M : Set (Fin (n+n)) → Prop),
    Monotone M ∧ f=predicate M ∘ dual ∧
    ∀ (K : Type) [Field K], Realizes K E.pool b M

def rowCost (f : BooleanFunction n) := sInf {r | UniversalRows f r}

/-- For the minimum baseline alone it suffices to use the two-element field. -/
def BinaryBase (f : BooleanFunction n) (b : ℕ) :=
  ∃ (r : ℕ) (E : Form (Fin (n+n)) (Fin r)) (M : Set (Fin (n+n)) → Prop),
    f=predicate M ∘ dual ∧ Realizes (ZMod 2) E.pool b M

def baseCost (f : BooleanFunction n) := sInf {b | BinaryBase f b}

theorem veto_attained (f : BooleanFunction n) :
    ∃ h, h+witnessCost h (2^h) f=vetoCost f :=
  Nat.sInf_mem (Set.range_nonempty _)

theorem veto_le (f : BooleanFunction n) (h : ℕ) :
    vetoCost f ≤ h+witnessCost h (2^h) f :=
  Nat.sInf_le (s:=Set.range fun k => k+witnessCost k (2^k) f) ⟨h,rfl⟩

theorem rows_spec (f : BooleanFunction n) :
    ∃ r ≤ 16*n+192*vetoCost f+20, UniversalRows f r := by
  obtain ⟨h,hh⟩ := veto_attained f
  obtain ⟨r,b,hr,_,E,M,hm,hf,hp⟩ := witness_price.{0} f h
  exact ⟨r,by omega,b,E,M,hm,hf,hp⟩

theorem row_attained (f : BooleanFunction n) : UniversalRows f (rowCost f) := by
  obtain ⟨r,_,hr⟩ := rows_spec f
  exact Nat.sInf_mem (s:={r | UniversalRows f r}) ⟨r,hr⟩

theorem row_le_veto (f : BooleanFunction n) : rowCost f ≤ 16*n+192*vetoCost f+20 := by
  obtain ⟨r,hr,he⟩ := rows_spec f
  exact (Nat.sInf_le (s:={r | UniversalRows f r}) he).trans hr

theorem base_attained (f : BooleanFunction n) : BinaryBase f (baseCost f) := by
  obtain ⟨b,E,M,_,hf,hp⟩ := row_attained f
  exact Nat.sInf_mem (s:={b | BinaryBase f b}) ⟨b,_,E,M,hf,hp (ZMod 2)⟩

theorem base_le_row (f : BooleanFunction n) : baseCost f ≤ rowCost f := by
  obtain ⟨b,E,M,_,hf,hp⟩ := row_attained f
  exact (Nat.sInf_le (s:={b | BinaryBase f b}) ⟨_,E,M,hf,hp (ZMod 2)⟩).trans
    (Certificate.base_le (hp (ZMod 2)))

theorem base_le_of_pool {I J : Type*} [Fintype I] [DecidableEq I]
    {b : ℕ} {P : BinaryPool (Fin (n+n)) I J} {M : Set (Fin (n+n)) → Prop}
    (hp : Realizes (ZMod 2) P b M) :
    baseCost (predicate M ∘ dual (n:=n)) ≤ b := by
  obtain ⟨r,_,E,he⟩ := hp.compress
  exact Nat.sInf_le (s:={b | BinaryBase (predicate M ∘ dual (n:=n)) b}) ⟨r,E,M,rfl,he⟩

def budget (n b : ℕ) :=
  width (2*(b+1)) b + (n+verificationCost (n+n) (2*(b+1)) b)

theorem budget_eq (n b : ℕ) :
    budget n b = 12*b^2+20*b+8+n+4*(b+1)^2*(15*b+4*n+36)+2 := by
  rw [budget,width_eq,verificationCost]
  ring

theorem veto_le_base (f : BooleanFunction n) : vetoCost f ≤ budget n (baseCost f) := by
  obtain ⟨r,E,M,hf,hp⟩ := base_attained f
  obtain ⟨t,ht,Q,hq⟩ := hp.compress
  have hv := restricted_cost hq
  rw [← hf] at hv
  apply (veto_le f (width t (baseCost f))).trans
  apply (Nat.add_le_add_left hv _).trans
  unfold budget verificationCost
  rw [width_eq,width_eq]
  gcongr

end Quantified

end Switching

end QGCT.Cycles
