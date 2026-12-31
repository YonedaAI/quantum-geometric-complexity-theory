module

public import QGCT.Quantum.GuardTriples

/-!
# Stopping a bounded number of parallel elimination rounds

Each operation decreases the number of active inputs and live
gates together, and preserves the inequality charging three binary
gates per input assignment. Some stage has few remaining triples
and few thin live gates.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    (D : Chart C A)

def paid : Prop := D.binary.card + 3*A.card ≤ C.size + 3*D.active.card

def population := D.live.card + D.active.card

def remainder := D.thin.card + D.candidates.card

def radius : ℕ → ℕ → ℕ
  | 0, P => P
  | k+1, P => radius k (3*(P+2))

lemma radius_le (k P : ℕ) : P ≤ radius k P := by
  induction k generalizing P with
  | zero => exact le_rfl
  | succ k ih =>
    rw [radius]
    exact le_trans (by omega) (ih _)

lemma round (hp : D.paid) (hb : D.Bound P) :
    ∃ F : Chart C A, F.paid ∧ F.Bound (3*(P+2)) ∧
      D.remainder + 15*F.population ≤ 15*D.population + 1 := by
  unfold paid at hp
  obtain ⟨T,hT,hsep,ht⟩ := D.thin_pack (D.thin.erase D.out) (erase_subset _ _)
  obtain ⟨S,hS,z,hs,hdrop⟩ := D.triple_pack
  have hthin : D.thin.card ≤ 3*T.card + 1 := by
    by_cases ho : D.out ∈ D.thin
    · rw [card_erase_of_mem ho] at ht
      omega
    rw [erase_eq_of_notMem ho] at ht
    omega
  by_cases h : S.card ≤ T.card
  · let F := (D.passThrough hsep).apply
    have hl : F.live.card + T.card = D.live.card :=
      D.bypass_live hsep (fun h' => (mem_erase.mp (hT h')).1 rfl)
    have ha : F.active = D.active := rfl
    have hc : F.binary.card ≤ D.binary.card := card_le_card (Update.binary _)
    refine ⟨F,?_,fun g => (D.bypass_bound hsep hb g).trans (by omega),?_⟩
    · unfold paid
      rw [ha]
      omega
    unfold remainder population
    rw [ha]
    omega
  let F := D.simplify hS z
  have hc : F.binary.card + 3*S.card ≤ D.binary.card := hdrop hS
  have ha : F.active.card + S.card = D.active.card := card_sdiff_add_card_eq_card hS
  have hl : F.live.card ≤ D.live.card := card_le_card sdiff_subset
  refine ⟨F,?_,D.simplify_bound hS z hb,?_⟩
  · unfold paid
    omega
  unfold remainder population
  omega

theorem stop (hp : D.paid) (hb : D.Bound P) (k : ℕ) :
    ∃ F : Chart C A, F.paid ∧ F.Bound (radius k P) ∧
      k*F.remainder ≤ 15*D.population + k := by
  induction k generalizing P D with
  | zero => exact ⟨D,hp,hb,by simp⟩
  | succ k ih =>
    obtain ⟨E,he,he',h₁⟩ := D.round hp hb
    obtain ⟨F,hf,hf',h₂⟩ := ih E he he'
    by_cases h : D.remainder ≤ F.remainder
    · refine ⟨D,hp,fun g => (hb g).trans (radius_le _ _),?_⟩
      have := Nat.mul_le_mul_left k h
      rw [Nat.succ_mul]
      omega
    refine ⟨F,hf,hf',?_⟩
    rw [Nat.succ_mul]
    omega

theorem stopping (o : Fin C.size) (ho : C.outputs 0 = .gate o) (A : Finset (Fin n)) (k : ℕ) :
    ∃ F : Chart C A, F.paid ∧ F.Bound (radius k 0) ∧
      k*F.remainder ≤ 15*(C.size+A.card) + k := by
  let I := initial A o ho
  have h₁ : I.paid := Nat.add_le_add_right ((card_le_card I.binary_subset).trans I.live_le) _
  have h₂ : I.Bound 0 := fun _ => card_empty.le
  have h₃ : I.population = C.size+A.card := by simp [population,I,initial]
  rw [← h₃]
  exact I.stop h₁ h₂ k

end QGCT.Quantum.Guard.Chart
