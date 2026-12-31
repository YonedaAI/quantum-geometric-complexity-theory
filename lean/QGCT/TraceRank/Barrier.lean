module

public import QGCT.TraceRank.Observer
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# A superpolynomial reconstruction cost coexists with uniformly small gate prices
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.TraceRank

variable {X Y : Type*} {f g : X → Y → ℂ} {k l : ℕ}
open Langlands.Arithmetic Alignment Pairing

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter
attribute [local instance high] labelDec

def Admits (m t : ℕ) : Prop :=
  ∃ T : Finset (Finset (Label m)), ∃ q c b, EulerRule m T q c b ∧ T.card ≤ t

theorem exists_rule (m : ℕ) : ∃ t, Admits m t := by
  let I := Label m
  let T := (univ : Finset I).powerset
  let C := 2 * (2 : ℂ) ^ Fintype.card I
  have hn : C ≠ 0 := by simp [C]
  refine ⟨T.card,T,fun _ => 2,fun _ => C⁻¹,0,?_,le_rfl⟩
  intro x
  have ha : (answer (instanceTable (m := m) x) : ℂ) = if distinct x then 1 else 0 := by
    simp only [answer,direct]
    split <;> simp
  rw [zero_add,← mul_sum]
  have he := total 2 (empty_root (left x) (right x))
  change (∑ S ∈ T, PowerSeries.coeff 1 (series 2 ⊥ (instanceTable x) S)) =
    (↑(2:ℕ) : ℂ) * (2 ^ Fintype.card I * (answer (instanceTable x) : ℂ)) at he
  rw [he,← mul_assoc (↑(2:ℕ) : ℂ),Nat.cast_ofNat,← mul_assoc,inv_mul_cancel₀ hn,one_mul,ha]

def minimum (m : ℕ) := Nat.find (exists_rule m)

theorem growth {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∀ᶠ m in atTop, f m < minimum m := by
  filter_upwards [eventually_ge_atTop 5,PolynomiallyBounded.eventually_lt_two_pow hf] with m hm he
  have hx : Admits m (minimum m) := Nat.find_spec (exists_rule m)
  obtain ⟨T,q,c,b,h,ht⟩ := hx
  have hm' : m ≤ m*m - 2*m := by
    have : 3*m ≤ m*m := Nat.mul_le_mul_right _ (by omega)
    omega
  exact he.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) hm').trans
    ((exponential_floor hm h.bound).le.trans ht))

theorem not_polynomial : ¬ PolynomiallyBounded minimum := by
  intro hp
  obtain ⟨m,hm⟩ := (growth hp).exists
  exact (lt_irrefl _ hm)

def readPrice (p : Prices) (m : ℕ) :=
  (p (m*m+m*m)).value {distinct (n := m*m)}

theorem read_bound (p : Prices) (m : ℕ) : readPrice p m ≤ m*m*5+1 :=
  ((p _).circuit_bound _).trans (easy _)

/-- The resource variable covers all public and witness bits, the cost
of the encoded verifier, and any gate price of the decision bit. -/
def totalSize (p : Prices) (m : ℕ) :=
  (m*m+m*m) + (m+m) + complexity interpretation (single (checker (m := m))) + readPrice p m

theorem total_bound (p : Prices) : PolynomiallyBounded (totalSize p) := by
  have hv : PolynomiallyBounded (fun m => m*m+m*m + (m+m) + (m * (14*m+9) + 1) + (m*m*5+1)) := by
    fun_prop
  exact hv.mono_of_le fun m =>
    Nat.add_le_add (Nat.add_le_add_left (checker_cost m) _) (read_bound p m)

theorem no_transfer (p : Prices) {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∀ᶠ m in atTop, f (totalSize p m) < minimum m := by
  have he := total_bound p
  exact growth (f := fun m => f (totalSize p m)) (by fun_prop)

/-- The same cutoff works for every legal price, including an optimal
price or a price tailored to the length. -/
theorem uniform_barrier {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∀ᶠ m in atTop, ∀ p : Prices, f (totalSize p m) < minimum m := by
  obtain ⟨C,d,h⟩ := polynomiallyBounded_iff_le.mp hf
  let B (m : ℕ) := m*m+m*m + (m+m) + (m*(14*m+9)+1) + (m*m*5+1)
  have hp : PolynomiallyBounded (fun m => C * (B m + 1)^d) := by
    unfold B
    fun_prop
  filter_upwards [growth hp] with m hm p
  have hb : totalSize p m ≤ B m :=
    Nat.add_le_add (Nat.add_le_add_left (checker_cost m) _) (read_bound p m)
  exact lt_of_le_of_lt ((h _).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) d))) hm
end QGCT.TraceRank
