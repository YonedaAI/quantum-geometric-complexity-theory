module

public import QGCT.Gap.PeriodDominance
public import QGCT.Gap.TwistJoint

/-!
# Replication and exact padding

Disjoint copies add the two finite objectives at every scale.
A collection of disjoint individual ORs then gives padding
with exactly linear costs on both sides.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

namespace Copies

variable {G : Family m} {k : ℕ}

theorem pays_iff (F : Family n) (N k : ℕ) :
    Block.Pays F N k ↔ k ≤ payment (outputs F) N := by
  constructor
  · rintro ⟨p,hp⟩
    exact hp.trans (le_payment p _)
  intro h
  obtain ⟨p,hp⟩ := payment_attained (outputs F) N
  exact ⟨p,h.trans_eq hp.symm⟩

theorem payment_direct (F : Family n) (G : Family m) (N : ℕ) :
    payment (outputs (Block.direct F G)) N = payment (outputs F) N + payment (outputs G) N := by
  have h := (pays_iff (Block.direct F G) N _).mpr le_rfl
  rw [Block.pays] at h
  obtain ⟨a,b,ha,hb,he⟩ := h
  apply le_antisymm (he.trans (Nat.add_le_add ((pays_iff _ _ _).mp ha) ((pays_iff _ _ _).mp hb)))
  rw [← pays_iff,Block.pays]
  exact ⟨_,_,(pays_iff F N _).mpr le_rfl,(pays_iff G N _).mpr le_rfl,le_rfl⟩

theorem empty_batch (n N : ℕ) : batchCost (outputs (∅ : Family n)) N = 0 := by
  have hc : Covers (∅ : Family n) N 0 := by simp [Covers]
  exact Nat.eq_zero_of_le_zero (by simpa using hc.upper)

theorem empty_price (n N : ℕ) : payment (outputs (∅ : Family n)) N = 0 :=
  Nat.eq_zero_of_le_zero ((payment_le _ _).trans_eq (empty_batch _ _))

theorem rate (F : Family n) (k : ℕ)
    (hb : batchCost (outputs F) 1 = k) (hp : payment (outputs F) 1 = k) :
    maximumPrice (outputs F) = k := by
  have h₁ := payment_bound (outputs F) 1
  have h₂ := ((bounded_overhead (outputs F)).choose_spec 1).1
  rw [hp,Nat.cast_one,one_mul] at h₁
  rw [hb,Nat.cast_one,one_mul] at h₂
  exact le_antisymm h₂ h₁

def copies (F : Family n) : (k : ℕ) → Family (n*k)
  | 0 => ∅
  | k+1 => Block.direct (copies F k) F

theorem count (F : Family n) (k : ℕ) : (copies F k).card = k*F.card := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies,Block.card,ih,Nat.succ_mul]

theorem batch (F : Family n) (k N : ℕ) :
    batchCost (outputs (copies F k)) N = k*batchCost (outputs F) N := by
  induction k with
  | zero => rw [copies,empty_batch,zero_mul]
  | succ k ih => rw [copies,Block.batch,ih,Nat.succ_mul]

theorem price (F : Family n) (k N : ℕ) :
    payment (outputs (copies F k)) N = k*payment (outputs F) N := by
  induction k with
  | zero => rw [copies,empty_price,zero_mul]
  | succ k ih => rw [copies,payment_direct,ih,Nat.succ_mul]

theorem maximum (F : Family n) (k : ℕ) :
    maximumPrice (outputs (copies F k)) = k*maximumPrice (outputs F) := by
  induction k with
  | zero =>
    rw [copies,Nat.cast_zero,zero_mul]
    exact (rate _ 0 (empty_batch _ _) (empty_price _ _)).trans Nat.cast_zero
  | succ k ih =>
    rw [copies,Block.maximum,ih,Nat.cast_succ,add_mul,one_mul]

def solo : Family 3 := {⟨univ,by simp⟩}

theorem solo_exact (N : ℕ) :
    batchCost (outputs solo) N = 2*N ∧ payment (outputs solo) N = 2*N := by
  let t : Triple 3 := ⟨univ,by simp⟩
  obtain ⟨D,hD⟩ := Block.hit_some t
  let u (E : Pair 3) := if E = D then N else 0
  have hc : Incidence.Demand (edges solo) N u := by
    intro i
    have he : i.val = t := mem_singleton.mp i.property
    simp [edges,he,u,hD]
  have hp : Capacity solo N (fun _ => N) := by
    intro E
    simp [pairLoad,solo]
    split <;> omega
  have hs := le_payment hp.price (outputs solo)
  rw [hp.price_value] at hs
  have hu := cover_bound hc
  have ht : solo.card = 1 := card_singleton _
  have hv : ∑ _ ∈ solo, N = N := by simp [ht]
  have hx : ∑ E, u E = N := by simp [u]
  rw [ht,hv] at hs
  rw [ht,hx] at hu
  have := payment_le (outputs solo) N
  omega


def pad (F : Family n) (k : ℕ) := Block.direct (copies F 2) (copies solo k)

theorem pad_count (F : Family n) (k : ℕ) : (pad F k).card = 2*F.card + k := by
  rw [pad,Block.card,count,count,show solo.card = 1 from card_singleton _,mul_one]

theorem pad_batch (F : Family n) (k N : ℕ) :
    batchCost (outputs (pad F k)) N = 2*(batchCost (outputs F) N + N*k) := by
  rw [pad,Block.batch,batch,batch,(solo_exact N).1]
  ring

theorem pad_price (F : Family n) (k N : ℕ) :
    payment (outputs (pad F k)) N = 2*(payment (outputs F) N + N*k) := by
  rw [pad,payment_direct,price,price,(solo_exact N).2]
  ring

theorem pad_max (F : Family n) (k : ℕ) :
    maximumPrice (outputs (pad F k)) = 2*(maximumPrice (outputs F) + k) := by
  have ht := rate solo _ (solo_exact 1).1 (solo_exact 1).2
  rw [pad,Block.maximum,maximum,maximum,ht]
  push_cast
  ring

structure Same (F : Family n) (G : Family m) : Prop where
  count : G.card = F.card
  price : maximumPrice (outputs G) = maximumPrice (outputs F)
  batch : ∀ N, batchCost (outputs G) N = batchCost (outputs F) N
  paid : ∀ N, payment (outputs G) N = payment (outputs F) N

theorem extend (F : Family n) (h : n ≤ m) : ∃ G : Family m, Same F G := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  let E : Family l := ∅
  have he := rate E 0 (empty_batch _ _) (empty_price _ _)
  refine ⟨Block.direct F E,by rw [Block.card]; simp [E],?_,?_,?_⟩
  · rw [Block.maximum,he,Nat.cast_zero,add_zero]
  · exact fun N => by rw [Block.batch,empty_batch,add_zero]
  exact fun N => by rw [payment_direct,empty_price,add_zero]

end Copies

end QGCT.Gap.Cover.Determinants
