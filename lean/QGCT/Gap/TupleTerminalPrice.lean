module

public import QGCT.Gap.TupleTerminalEnvelope

/-!
# Exact terminal discount for every integral gate budget

No change of denominator is needed. Every paid-price bound
yields a bound smaller by at most the mandatory charge with
terminal gates free. Adding terminal cardinality restores
the entire charge.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Terminal

variable {E U V W : Pool n} {x y z : BooleanFunction n} {a c : ℕ}
  {A B C : Multiset (Pool n)} {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}


def Cheap (E : Pool n) (p : SubmodPrice n b) : Prop :=
  ∀ S (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
    (∀ i, v i ∈ S) → applyGate o v ∈ E → p.value (insert (applyGate o v) S) ≤ p.value S

variable (p : SubmodPrice n b)

theorem bottom (E S : Pool n) : envelope p E ∅ ≤ envelope p E S :=
  increasing p E (Set.empty_subset _)

theorem bottom_le (E : Pool n) : envelope p E ∅ ≤ b*E.ncard := by
  apply (upper p E (Set.empty_subset (inputs n))).trans
  rw [score,p.free,Nat.zero_add]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

def reduced (E : Pool n) : SubmodPrice n b where
  value S := envelope p E S - envelope p E ∅
  mono _ _ h := Nat.sub_le_sub_right (increasing p E h) _
  free := by rw [base,Nat.sub_self]
  submod S T := by
    have := bottom p E S
    have := bottom p E T
    have := bottom p E (S ∪ T)
    have := bottom p E (S ∩ T)
    have := envelope_square p E S T
    omega
  step S o v hv := by
    have := fits p E (o:=o) (v:=v) hv
    omega

theorem cheap (E : Pool n) : Cheap E (reduced p E) :=
  fun _ o v hv hx => Nat.sub_le_sub_right (waived p (o:=o) (v:=v) hv hx) _

theorem reduced_eq (h : E ⊆ T) :
    (reduced p E).value T + envelope p E ∅ = p.value T := by
  change envelope p E T - _ + _ = _
  rw [Nat.sub_add_cancel (bottom p E T),final p h]

theorem deduct (h : E ⊆ T) :
    p.value T ≤ (reduced p E).value T + b*E.ncard :=
  (reduced_eq p h).ge.trans (Nat.add_le_add_left (bottom_le p E) _)

def charged (he : Disjoint E (inputs n)) (hp : Cheap E p) : SubmodPrice n b where
  value S := p.value S + b*count E S
  mono _ _ h := Nat.add_le_add (p.mono h) (Nat.mul_le_mul_left _ (mono E h))
  free := by rw [p.free,no_inputs he,mul_zero,add_zero]
  submod S T := by
    have h := congrArg (b * ·) (square E S T)
    rw [mul_add,mul_add] at h
    have := p.submod S T
    omega
  step S o v hv := by
    by_cases hx : applyGate o v ∈ E
    · have hh := Nat.mul_le_mul_left b (grow E S (applyGate o v))
      rw [mul_add,mul_one] at hh
      have := hp _ o v hv hx
      omega
    rw [stable hx]
    have := p.step S o v hv
    omega

theorem charged_eq (he : Disjoint E (inputs n)) (hp : Cheap E p) (ht : E ⊆ T) :
    (charged p he hp).value T = p.value T + b*E.ncard := by
  change p.value T + b*count E T = _
  rw [exact_count ht]

theorem exact_integer (he : Disjoint E (inputs n)) (ht : E ⊆ T) (b a : ℕ) :
    (∃ p : SubmodPrice n b, a+b*E.ncard ≤ p.value T) ↔
      ∃ q : SubmodPrice n b, Cheap E q ∧ a ≤ q.value T := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨_,cheap p E,Nat.le_of_add_le_add_right (hp.trans (deduct p ht))⟩
  rintro ⟨q,hq,h⟩
  exact ⟨_,(Nat.add_le_add_right h _).trans_eq (charged_eq q he hq ht).symm⟩

theorem exact_price (he : Disjoint E (inputs n)) (ht : E ⊆ T) :
    ∃ b, 0 < b ∧ ∃ p : SubmodPrice n b, Cheap E p ∧
      maximumPrice T = (p.value T:ℝ)/b + E.ncard := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained T
  let q := reduced p E
  refine ⟨b,hb,q,cheap p E,le_antisymm ?_ ?_⟩
  · rw [← hp,div_le_iff₀ (by positivity : (0:ℝ) < b),add_mul,div_mul_cancel₀ _ (by positivity),
      mul_comm (E.ncard:ℝ)]
    exact_mod_cast deduct p ht
  have hh := price_le_maximum (charged q he (cheap p E)) hb T
  rw [charged_eq _ _ _ ht,Nat.cast_add,Nat.cast_mul,add_div,
    mul_div_cancel_left₀ _ (show (b:ℝ) ≠ 0 by positivity)] at hh
  exact hh

end Terminal

end QGCT.Gap.Tuple