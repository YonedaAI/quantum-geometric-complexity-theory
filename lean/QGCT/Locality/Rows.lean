module

public import QGCT.Locality.Fee

/-!
# A budget shared by monotone charges on small sets of inputs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

/-- Only the data relevant to adding a single wire must be local.
The full pool can be used as a background. -/
structure Row (n : ℕ) where
  points : Finset (BitString n)
  value : Pool n → ℝ
  mono : Monotone value
  agree (S : Pool n) {f g : BooleanFunction n}
    (h : ∀ x ∈ points, f x = g x) : value (insert f S) = value (insert g S)

def restrictTo (R : Finset (BitString n)) (S : Pool n) : Set (↥R → Bool) :=
  (fun f : BooleanFunction n => fun x : ↥R => f x.val) '' S

def fromTable (R : Finset (BitString n)) (p : Set (↥R → Bool) → ℝ)
    (hp : Monotone p) : Row n where
  points := R
  value S := p (restrictTo R S)
  mono _ _ h := hp (Set.image_mono h)
  agree S f g h := by
    have he : (fun x : ↥R => f x.val) = (fun x : ↥R => g x.val) :=
      funext fun x => h _ x.property
    simp only [restrictTo,Set.image_insert_eq,he]

def Row.charge (r : Row n) (S : Pool n) (f : BooleanFunction n) :=
  r.value (insert f S) - r.value S

theorem Row.nonneg (r : Row n) (S : Pool n) (f : BooleanFunction n) : 0 ≤ r.charge S f :=
  sub_nonneg.mpr (r.mono (Set.subset_insert _ _))

structure Model (n : ℕ) (I : Type*) [Fintype I] where
  row : I → Row n
  step (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ j, v j ∈ S) : ∑ i, (row i).charge S (applyGate o v) ≤ 1

namespace Model

variable {I : Type*} [Fintype I] (p : Model n I)

def fee (J : Finset I) : Fee n where
  value S := ∑ i ∈ J, (p.row i).value S
  mono _ _ h := sum_le_sum fun i _ => (p.row i).mono h
  step S o v hv := by
    rw [← sub_le_iff_le_add',← sum_sub_distrib]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ J)
      (fun i _ _ => (p.row i).nonneg S (applyGate o v))).trans (p.step S o v hv)

def total (J : Finset I) (S : Pool n) (f : BooleanFunction n) :=
  ∑ i ∈ J, (p.row i).charge S f

theorem total_eq (J : Finset I) (S : Pool n) (f : BooleanFunction n) :
    p.total J S f = (p.fee J).value (insert f S) - (p.fee J).value S := by
  simp only [total,fee,Row.charge,sum_sub_distrib]

theorem reverse_step (J : Finset I) {S : Pool n} (hs : inputs n ⊆ S) (f u : BooleanFunction n) :
    p.total J S f ≤ p.total J S (plus f u) + size u + 4 := by
  rw [total_eq,total_eq]
  linarith [(p.fee J).unmask hs f u]

theorem cost (J : Finset I) {S : Pool n} (hs : inputs n ⊆ S) (u : BooleanFunction n) :
    p.total J S u ≤ size u := by
  rw [total_eq]
  linarith [(p.fee J).extend hs u]

end Model

end QGCT.Locality
