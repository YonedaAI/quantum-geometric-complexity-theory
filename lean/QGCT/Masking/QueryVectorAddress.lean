module

public import QGCT.Masking.QueryVectorCubeCover

/-!
# Charge an entire output vector by one scalar table on data and address bits
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

open Cslib.Circuits.Boolean (interpretation)

def selectAny (S : Finset (Fin j)) : BooleanFunction (j+j) :=
  fun z => decide (∃ i ∈ S, front j j z i = true ∧ back j j z i = true)

theorem selectAny_size (S : Finset (Fin j)) : size (selectAny S) ≤ 2*#S+1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show selectAny (∅:Finset (Fin j)) = Noise.emptyTable (j+j) by
      funext x;simp [selectAny,Noise.emptyTable]]
    simpa using zero_size (j+j)
  | insert i S hi ih =>
    have h₁ : Synthesis interpretation (inputs (j+j)) {fun z => front j j z i} 0 :=
      Synthesis.of_mem ⟨Fin.castAdd j i,rfl⟩
    have h₂ : Synthesis interpretation (inputs (j+j)) {fun z => back j j z i} 0 :=
      Synthesis.of_mem ⟨Fin.natAdd j i,rfl⟩
    have hr : Synthesis interpretation (inputs (j+j)) {selectAny S} (size (selectAny S)) := by
      rw [size,← optimalPrice_singleton]
      exact pool_synthesis _ _
    have he : selectAny (insert i S) =
        fun z => (front j j z i && back j j z i) || selectAny S z := by
      funext z
      simp [selectAny]
    rw [he,card_insert_of_notMem hi]
    exact ((h₁.and h₂).or hr).complexity_le.trans (by omega)

def addressBus (F : BitString n → BitString j) (z : BitString (n+j)) :=
  Fin.append (F (front n j z)) (back n j z)

def multiplex (F : BitString n → BitString j) : BooleanFunction (n+j) :=
  selectAny univ ∘ addressBus F

theorem multiplex_read (F : BitString n → BitString j) (x : BitString n) (i : Fin j) :
    multiplex F (Fin.append x (Cube.point i)) = F x i := by
  simp [multiplex,selectAny,addressBus,Cube.point]

theorem multiplex_injective : Function.Injective (multiplex (n:=n) (j:=j)) := by
  intro F G he
  funext x i
  rw [← multiplex_read F x i,he,multiplex_read]

theorem maximum_inputs {S T : Pool n} (hu : S ⊆ inputs n ∪ T) :
    maximumPrice S ≤ maximumPrice T := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained S
  rw [← hp]
  apply le_trans _ (price_le_maximum p hb T)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := (p.mono hu).trans (price_union p (inputs n) T)
  rw [p.free,zero_add] at hh
  exact Nat.cast_le.mpr hh

theorem address_free (F : BitString n → BitString j) :
    maximumPrice (coordinates (addressBus F)) ≤ maximumPrice (coordinates F) := by
  let T := coordinates (F ∘ front n j)
  have hu : coordinates (addressBus F) ⊆ inputs (n+j) ∪ T := by
    rintro _ ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i => exact Or.inr ⟨i,by funext x;simp [addressBus]⟩
    | right i => exact Or.inl ⟨Fin.natAdd n i,funext fun x => (Fin.append_right (F (front n j x)) (back n j x) i).symm⟩
  have hf : poolCost (coordinates (front n j)) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply le_trans _ (optimalPrice (n+j)).free.le
    apply (optimalPrice (n+j)).mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.castAdd j i,rfl⟩
  have ht : maximumPrice T ≤ maximumPrice (coordinates F) := by
    have hh := maximum_substitution (front n j) (coordinates F)
    rw [coords_comp] at hh
    exact hh.trans ((add_le_add_left (maximum_cost _) _).trans_eq (by rw [hf];simp))
  exact (maximum_inputs hu).trans ht

theorem multiplex_cheap (q : Mode) (F : BitString n → BitString j)
    (h : q.cost (coordinates F) ≤ k) : Cheap (k+(2*j+1)) (multiplex F) := by
  rw [Cheap,Nat.cast_add]
  exact (maximum_singleton _ _).trans (add_le_add
    ((address_free _).trans ((q.price_le _).trans (Nat.cast_le.mpr h)))
    ((maximum_complexity _).trans (Nat.cast_le.mpr (by simpa [size] using selectAny_size (j:=j) univ))))

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
