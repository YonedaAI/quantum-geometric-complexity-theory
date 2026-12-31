module

public import QGCT.Masking.QueryWitnessPrice
public import QGCT.Masking.ArithmeticDegree
public import QGCT.Langlands.ArithmeticSinglePlace

/-!
# Recovering quantum witness capability from arithmetic data

The global affine-line coefficient and every individual odd-degree
place recover the same network comparison. Even-degree places fail
even if one is given the full local denominator for every parity
probe. The obstruction already occurs for two constant tables.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField PowerSeries
open scoped Classical PowerSeries.WithPiTopology

namespace Coherent.Witness

variable {n t : ℕ} {x : BooleanFunction n} {F : Finset (BooleanFunction n)}
    {X : Type*} [PseudoMetricSpace X] {a b : X}

def zeroTable (n : ℕ) : BooleanFunction n := fun _ => false

def oneTable (n : ℕ) : BooleanFunction n := fun _ => true

theorem one_possible (n : ℕ) (ht : 0 < t) :
    Possible (cloud {zeroTable n}) (oneTable n) t := by
  let p : BooleanFunction n → ℂ := fun g => if g (origin n) then 1 else 0
  have hp : Expansion t p := by
    apply Expansion.supported _ {origin n} (by rw [card_singleton]; exact ht)
    intro f g h
    simp [p,h _ (mem_singleton_self _)]
  refine polynomial_possible hp ⟨by simp [p,oneTable],fun f hf => ?_⟩
  obtain ⟨g,hg,y,rfl⟩ := mem_cloud.mp hf
  rw [mem_singleton] at hg
  simp [p,hg,translates,zeroTable]

theorem zero_impossible (n t : ℕ) : ¬ Possible (cloud {zeroTable n}) (zeroTable n) t :=
  fun h => h.out (own_cloud (mem_singleton_self _))

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H) (P : Place K)

theorem euler_criterion (hab : 0 < dist a b) :
    Possible (cloud F) x t ↔ Exposed (t := t) a b (Recovery.globalData h s n (2*t)) F x := by
  rw [Recovery.globalData_eq,network_criterion hab]

def localRecovered (n t : ℕ) : Data n t := fun f S =>
  Function.invFun (fun r : ℝ => r ^ Nat.gcd H.index (degree P))
    (Recovery.localData h s P n (2*t) f S)

theorem localRecovered_eq (ho : Odd (degree P)) (n t : ℕ) :
    localRecovered h s P n t = Recovery.distinct n (2*t) := by
  have he := Nat.odd_mul.mp (show Odd (degree P / Nat.gcd H.index (degree P) *
      Nat.gcd H.index (degree P)) by rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)])
  funext f S
  rw [localRecovered,Recovery.localData_eq h s he.1]
  exact Function.leftInverse_invFun he.2.pow_injective _

theorem place_criterion (ho : Odd (degree P)) (hab : 0 < dist a b) :
    Possible (cloud F) x t ↔ Exposed a b (localRecovered h s P n t) F x := by
  rw [localRecovered_eq _ _ _ ho,network_criterion hab]

def Knows (n t : ℕ) (profile : BooleanFunction n → Recovery.Tests n (2*t) → PowerSeries ℂ) :=
  ∀ (F : Finset (BooleanFunction n)) (x y : BooleanFunction n), profile x = profile y →
    (Possible (cloud F) x t ↔ Possible (cloud F) y t)

def localProfile (n t : ℕ) (f : BooleanFunction n) (S : Recovery.Tests n (2*t)) :=
  probeFactor h s (parityProbe (translates f) S.val) P

theorem transfer_possible {u v : BooleanFunction n}
    (he : Recovery.distinct n (2*t) u = Recovery.distinct n (2*t) v)
    (hh : Possible (cloud F) u t) : Possible (cloud F) v t := by
  have ha : Agreement u v (2*t) := by
    rw [agreement_iff_markedMatch,← walshAgreement_iff_markedMatch]
    intro S hs
    rw [translates_walsh,translates_walsh]
    exact congrArg Complex.ofReal (congrFun he ⟨S,hs⟩)
  obtain ⟨E,hu,hf⟩ := hh
  have hs := same_of_agreement ha E.Z E.x E.unit E.U E.A E.symm E.effect
  change ∑ a, E.accept (translates u a) = ∑ a, E.accept (translates v a) at hs
  have hx : 0 < E.accept (translates u (origin n)) := by
    rwa [show translates u (origin n) = u by funext y; simp [translates,shift_comm (origin n)]]
  have hl := hx.trans_le (single_le_sum (f := fun a => E.accept (translates u a))
    (fun i _ => (E.effect _).1) (mem_univ _))
  rw [hs] at hl
  by_contra hn
  apply hl.not_ge
  exact sum_nonpos (fun a _ => le_of_not_gt (fun hy => hn
    (Possible.of_translate (a := a) ⟨E,hy,hf⟩)))

theorem possible_of_equal (F : Finset (BooleanFunction n)) {u v : BooleanFunction n}
    (he : Recovery.distinct n (2*t) u = Recovery.distinct n (2*t) v) :
    Possible (cloud F) u t ↔ Possible (cloud F) v t :=
  ⟨transfer_possible he,transfer_possible he.symm⟩

theorem constant_same (hp : Even (degree P)) (n t : ℕ) :
    localProfile h s P n t (zeroTable n) = localProfile h s P n t (oneTable n) := by
  funext S
  have hi (b : Bool) :
      parityProbe (translates (fun _ : BitString n => b)) S.val =
        fun _ : BitString n => decide (QGCT.Langlands.Arithmetic.walsh (fun _ => b) S.val = -1) := rfl
  unfold localProfile zeroTable oneTable
  rw [hi,hi]
  suffices ∀ b c : Bool, probeFactor h s (fun _ : BitString n => b) P =
      probeFactor h s (fun _ : BitString n => c) P from this _ _
  intro b c
  cases b <;> cases c
  · rfl
  · exact probeFactor_complement h s s (fun _ => false) hp
  · exact probeFactor_complement h s s (fun _ => true) hp
  rfl

theorem knows_iff (n : ℕ) (ht : 0 < t) :
    Knows n t (localProfile h s P n t) ↔ Odd (degree P) := by
  constructor
  · intro hk
    by_contra hn
    have he := hk {zeroTable n} _ _ (constant_same h s P (Nat.not_odd_iff_even.mp hn) n t)
    exact zero_impossible n t (he.mpr (one_possible n ht))
  intro ho F u v he
  apply possible_of_equal
  rw [← localRecovered_eq h s P ho]
  funext S
  have hi := congrFun he S
  unfold localProfile at hi
  rw [localRecovered,localRecovered,Recovery.localData,Recovery.localData,hi]

end Coherent.Witness

end QGCT.Masking
