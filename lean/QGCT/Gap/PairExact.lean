module

public import QGCT.Gap.PairSaving
public import QGCT.Gap.FullConstruction

/-!
# Sharpness over the positive basis

Append ten actual gates per block, merging block outputs
by one binary disjunction per additional block. The exact
construction is costed for every operation schedule.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {I : Type} {c : I × Vertex ↪ Fin n}

open Slices.Full

variable {u v : Wire n}

theorem join_wire (p : Program signature n k) (hu : u ∈ available interpretation p)
    (hv : v ∈ available interpretation p) :
    ∃ q : Program signature n (k+1), available interpretation p ⊆ available interpretation q ∧
      joinBit u v ∈ available interpretation q ∧ ∀ w, q.cost w = p.cost w + w .or := by
  let r (i : Fin 2) := if i.val = 0 then u else v
  exact Slices.Full.append p .or r (fun i => by unfold r; split <;> assumption)

theorem meet_wire (p : Program signature n k) (hu : u ∈ available interpretation p)
    (hv : v ∈ available interpretation p) :
    ∃ q : Program signature n (k+1), available interpretation p ⊆ available interpretation q ∧
      meetBit u v ∈ available interpretation q ∧ ∀ w, q.cost w = p.cost w + w .and := by
  let r (i : Fin 2) := if i.val = 0 then u else v
  exact Slices.Full.append p .and r (fun i => by unfold r; split <;> assumption)

theorem add_block (p : Program signature n k) (c : I × Vertex ↪ Fin n) (i : I) :
    ∃ q : Program signature n (k+10), available interpretation p ⊆ available interpretation q ∧
      block c i ∈ available interpretation q ∧
      ∀ w, q.cost w = p.cost w + 3*w .and + 7*w .or := by
  have inp {a} (q : Program signature n a) (j : Vertex) :
      source (c (i,j)) ∈ available interpretation q := ⟨.input _,rfl⟩
  obtain ⟨a,ha,xa,ca⟩ := join_wire p (inp p 6) (inp p 0)
  obtain ⟨b,hb,xb,cb⟩ := join_wire a xa (inp a 2)
  obtain ⟨d,hd,xd,cd⟩ := join_wire b (hb xa) (inp b 1)
  obtain ⟨e,he,xe,ce⟩ := join_wire d (inp d 6) (inp d 1)
  obtain ⟨f,hf,xf,cf⟩ := join_wire e xe (inp e 2)
  obtain ⟨g,hg,xg,cg⟩ := meet_wire f (inp f 3) xf
  obtain ⟨h,hh,xh,ch⟩ := meet_wire g (inp g 4) (hg (hf (he (hd xb))))
  obtain ⟨j,hj,xj,cj⟩ := meet_wire h (inp h 5) (hh (hg (hf (he xd))))
  obtain ⟨r,hr,xr,cr⟩ := join_wire j (hj (hh xg)) (hj xh)
  obtain ⟨t,ht,xt,ct⟩ := join_wire r xr (hr xj)
  refine ⟨t,fun _ h => ht (hr (hj (hh (hg (hf (he (hd (hb (ha h))))))))),xt,?_⟩
  intro w
  rw [ct,cr,cj,ch,cg,cf,ce,cd,cb,ca]
  omega

theorem plan (c : I × Vertex ↪ Fin n) (S : Finset I) (hs : S.Nonempty) :
    ∃ k, ∃ p : Program signature n k, gather c S ∈ available interpretation p ∧
      k+1 = 11*S.card ∧ ∀ w, p.cost w + w .or = S.card*(3*w .and + 8*w .or) := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert i S hi ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨k,p,hp,hk,hc⟩ := ih hn
      obtain ⟨q,hq,hb,hw⟩ := add_block p c i
      obtain ⟨r,_,hr,hv⟩ := join_wire q hb (hq hp)
      rw [insert_block,card_insert_of_notMem hi]
      refine ⟨_,r,hr,by omega,?_⟩
      intro w
      rw [hv,hw,add_mul,← hc]
      omega
    obtain ⟨q,_,hb,hw⟩ := add_block .empty c i
    rw [not_nonempty_iff_eq_empty.mp hn,insert_empty_eq,singleton,card_singleton]
    refine ⟨_,q,hb,rfl,?_⟩
    intro w
    rw [hw,show (Program.empty : Program signature n 0).cost w = 0 by rfl]
    omega

theorem target_program (hm : 0 < m) :
    ∃ p : Program signature (m*7) (11*m-1), target m ∈ available interpretation p ∧
      ∀ w, p.cost w + w .or = m*(3*w .and + 8*w .or) := by
  obtain ⟨k,p,hp,hk,hc⟩ := plan (layout m) univ (by simpa [← card_pos] using hm)
  rw [gather_all] at hp
  rw [card_univ,Fintype.card_fin] at hk hc
  rw [← hk,Nat.add_sub_cancel]
  exact ⟨p,hp,hc⟩

def positiveCosts (f : Wire n) := {t : ℕ | ∃ p : Program signature n t,
  f ∈ available interpretation p ∧ p.cost notCost = 0}

theorem positive_exact (hm : 0 < m) : IsLeast (positiveCosts (target m)) (11*m-1) := by
  constructor
  · obtain ⟨p,hp,hc⟩ := target_program hm
    exact ⟨p,hp,by simpa using hc notCost⟩
  rintro k ⟨p,hp,hc⟩
  have := positive_lower hm hp hc
  have := binary_upper p
  omega

theorem positive_gap (hm : 0 < m) (N : ℕ) {s : ℕ} (hs : s ∈ positiveCosts (target m)) :
    batchCost {target m} N + m*(N/2) ≤ N*s :=
  (target_batch hm N).trans (Nat.mul_le_mul_left _ ((positive_exact hm).2 hs))

end QGCT.Gap.PairTests
