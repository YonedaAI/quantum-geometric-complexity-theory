module

public import QGCT.Quantum.UniversalMaps

/-!
# A finite union estimate for sparse eight-stub maps
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open scoped Classical

variable {n m k s d : ℕ}

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

lemma union_bound {α β : Type} [DecidableEq β] (S : Finset α) (F : α → Finset β)
    (r : ℝ) (h : ∀ x ∈ S, ((F x).card : ℝ) ≤ r) :
    ((S.biUnion F).card : ℝ) ≤ S.card*r := by
  have hh : ((S.biUnion F).card : ℝ) ≤ ∑ x ∈ S, ((F x).card : ℝ) :=
    by exact_mod_cast (card_biUnion_le (s:=S) (t:=F))
  have he := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at he
  exact hh.trans he

abbrev Stubs (X : Type) := X × Fin 8

def incident (S : Finset X) : Finset (Stubs X) := S ×ˢ univ

omit [Fintype X] [DecidableEq X] in
lemma incident_card (S : Finset X) : (incident S).card = 8*S.card := by
  simp [incident,mul_comm]

def bad (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (s : ℕ) :=
  ((univ : Finset X).powersetCard s).biUnion fun S =>
    ((univ : Finset Y).powersetCard (5*s)).biUnion fun T => maps (incident S) T

lemma bad_bound (hs : 0 < s) (hn : Fintype.card X = 2*Fintype.card Y)
    (hd : 2000*s ≤ Fintype.card X) :
    ((bad X Y s).card : ℝ) ≤ (1/4:ℝ)^s*Fintype.card (Stubs X → Y) := by
  let p := (5*s/Fintype.card Y : ℝ)^(8*s)*Fintype.card (Stubs X → Y)
  have ht (S : Finset X) (he : S.card = s) (T : Finset Y) (hk : T.card = 5*s) :
      ((maps (incident S) T).card : ℝ) ≤ p := by
    simpa only [incident_card,he,hk,Nat.cast_mul,Nat.cast_ofNat,p] using
      maps_bound (incident S) T (by omega)
  unfold bad
  refine le_trans (union_bound _ _ (((univ : Finset Y).powersetCard (5*s)).card*p)
    (fun S e => union_bound _ _ p (fun T h => ht S (mem_powersetCard.mp e).2 T
      (mem_powersetCard.mp h).2))) ?_
  rw [card_powersetCard,card_powersetCard,card_univ,card_univ]
  unfold p
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sparse_estimate hs hn hd) (by positivity)


end QGCT.Quantum.Universal
