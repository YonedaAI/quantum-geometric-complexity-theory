module

public import QGCT.Locality.Signs

/-!
# A gate can retire at most two distinct projection signatures
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

namespace Signs

variable {a : Fin n → BitString m}

theorem witness {i : Fin n} {S : Pool n} {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}
    (hv : ∀ j, v j ∈ S) (h : Mark a i (applyGate o v) ∧ ¬Paid a i S) :
    ∃ j, signatureOf a (v j) = a i := by
  have he : ∃ j, v j (origin n) ≠ v j (edge i) := by
    by_contra! hh
    exact h.1.1 (congrArg (interpretation o) (funext hh))
  obtain ⟨j,hj⟩ := he
  exact ⟨j,by_contra fun hn => h.2 ⟨_,hv j,hj,Or.inr hn⟩⟩

theorem arity (o : Op) : signature.Arity o ≤ 2 := by cases o <;> decide +revert

theorem unit_gate (ha : Function.Injective a) (S : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ j, v j ∈ S) :
    ∑ i, (row a i).charge S (applyGate o v) ≤ 1 := by
  let U := univ.filter (fun i : Fin n => Mark a i (applyGate o v) ∧ ¬Paid a i S)
  have ht : U.image a ⊆ univ.image (fun j => signatureOf a (v j)) := by
    intro t h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj⟩ := witness hv (mem_filter.mp hi).2
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  have hu := (card_le_card ht).trans card_image_le
  rw [card_image_of_injective _ ha,card_univ,Fintype.card_fin] at hu
  have hh : (U.card:ℝ) ≤ 2 := by exact_mod_cast hu.trans (arity o)
  simp only [charge,← sum_filter,sum_const,nsmul_eq_mul]
  change (U.card:ℝ) * (1/2) ≤ 1
  linarith

def model (a : Fin n → BitString m) (ha : Function.Injective a) : Model n (Fin n) :=
  ⟨row a,unit_gate ha⟩

def nor (n : ℕ) : BooleanFunction n := fun x => decide (x = origin n)

theorem value (ha : Function.Injective a) :
    (model a ha).total univ (inputs n) (nor n) = (n:ℝ)/2 := by
  have he (i : Fin n) : edge i ≠ origin n := by
    intro h
    have hh := congrFun h i
    simp [edge,origin] at hh
  have h (i : Fin n) : Mark a i (nor n) := by simp [Mark,nor,he i]
  simp only [Model.total,model,charge,h,inputs_unpaid,not_false_eq_true,and_self,↓reduceIte,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem linear (n m : ℕ) (h : n ≤ 2^m) :
    ∃ p : Model n (Fin n), (∀ i, (p.row i).points.card ≤ m+2) ∧
      p.total univ (inputs n) (nor n) = (n:ℝ)/2 := by
  have hc : Fintype.card (Fin n) ≤ Fintype.card (BitString m) := by
    rwa [Fintype.card_fin,Moments.rows]
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨model a a.injective,fun i => width a i,value a.injective⟩

end Signs

end QGCT.Locality
