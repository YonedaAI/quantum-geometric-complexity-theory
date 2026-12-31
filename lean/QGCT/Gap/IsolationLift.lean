module

public import QGCT.Gap.IsolationErase
public import QGCT.Gap.LiftSources

/-!
# An exact direct sum against an arbitrary output pool

Append one independent seven-bit output to an arbitrary
simultaneous task. Its exact overhead is ten gates, even
under joint limits on size, binary gates and negations.
Constant outputs in the background pool are allowed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {ρ : BitString r → BitString n} {S T : Pool n} {Z : Finset (Wire n)}
  {f x y z : Wire n} {p : Program signature n k}

local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

variable {e : Vertex ⊕ Fin r ≃ Fin n} {U : Pool r}

def extend (e : Vertex ⊕ Fin r ≃ Fin n) (U : Pool r) : Pool n :=
  (fun g => g ∘ right e) '' U

def augment (e : Vertex ⊕ Fin r ≃ Fin n) (U : Pool r) : Pool n :=
  {seven ∘ left e} ∪ extend e U

theorem visible (e : Vertex ⊕ Fin r ≃ Fin n) : Independent e (seven ∘ left e) :=
  ⟨trivial,by intro a _ p; simp⟩

theorem carry_external {q : Program signature r m} {u : Wire r}
    (h : Carry (install e (ground 7)) q (u ∘ right e)) :
    u ∈ available interpretation q := by
  have he : u ∘ right e ∘ install e (ground 7) = u := by funext a; simp
  have hh : ¬ Flat (install e (ground 7)) (u ∘ right e) ∨ Static (u ∘ right e) := by
    by_cases hs : Flat (install e (ground 7)) (u ∘ right e)
    · have hu (a) : u a = u (ground r) := by simpa only [Function.comp_apply,right_install] using hs a
      exact Or.inr ⟨u (ground r),funext (fun a => hu _)⟩
    exact Or.inl hs
  exact he ▸ (show u ∘ right e ∘ install e (ground 7) ∈ available interpretation q from h hh)

theorem residual (hp : augment e U ⊆ available interpretation p) :
    ∃ m, ∃ q : Program signature r m, U ⊆ available interpretation q ∧
      m + 10 ≤ k ∧ q.cost bcost + 10 ≤ p.cost bcost ∧ q.cost notCost ≤ p.cost notCost := by
  obtain ⟨m,q,hq,hb,hc,ht⟩ := erase_ten (visible e) (hp (Or.inl (Set.mem_singleton _)))
  exact ⟨m,q,fun x hx => carry_external (e:=e) (hq _ (hp (Or.inr ⟨x,hx,rfl⟩))),hb,hc,ht⟩

theorem reindex (e : Vertex ⊕ Fin r ≃ Fin n) (p : Program signature r k) :
    ∃ q : Program signature n k, extend e (available interpretation p) ⊆ available interpretation q ∧
      ∀ w, q.cost w = p.cost w := by
  induction p with
  | empty =>
    refine ⟨.empty,?_,fun _ => rfl⟩
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    cases u with
    | input j => exact ⟨.input (e (.inr j)),rfl⟩
    | gate j => exact Fin.elim0 j
  | gate p l ih =>
    obtain ⟨q,hq,hc⟩ := ih
    let v := fun i => p.wireFunction interpretation (l.wires i)
    obtain ⟨t,ht,hv,hw⟩ := Slices.Full.append q l.op (fun i => v i ∘ right e)
      (fun i => hq ⟨_,⟨l.wires i,rfl⟩,rfl⟩)
    refine ⟨t,?_,fun w => by rw [hw,hc,Program.cost_gate]⟩
    rintro _ ⟨x,hx,rfl⟩
    rcases Set.mem_insert_iff.mp (available_step p l hx) with rfl|hp
    · exact hv
    exact ht (hq ⟨_,hp,rfl⟩)

def blockEmbedding (e : Vertex ⊕ Fin r ≃ Fin n) : Unit × Vertex ↪ Fin n where
  toFun u := e (.inl u.2)
  inj' := by
    rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ h
    simp at h
    rw [h]

theorem construct (e : Vertex ⊕ Fin r ≃ Fin n) {p : Program signature r k}
    (hp : U ⊆ available interpretation p) :
    ∃ q : Program signature n (k+10), augment e U ⊆ available interpretation q ∧
      ∀ w, q.cost w = p.cost w + 3*w .and + 7*w .or := by
  obtain ⟨t,ht,hw⟩ := reindex e p
  obtain ⟨q,hq,ha,hc⟩ := add_block t (blockEmbedding e) ()
  refine ⟨q,Set.union_subset (Set.singleton_subset_iff.mpr ha) ?_,fun w => by rw [hc,hw]⟩
  exact (Set.image_mono hp).trans (ht.trans hq)

def Resources (U : Pool r) (k b t : ℕ) :=
  ∃ m, ∃ p : Program signature r m, U ⊆ available interpretation p ∧
    m ≤ k ∧ p.cost bcost ≤ b ∧ p.cost notCost ≤ t

theorem resources (e : Vertex ⊕ Fin r ≃ Fin n) (U : Pool r) (k b t : ℕ) :
    Resources (augment e U) (k+10) (b+10) t ↔ Resources U k b t := by
  constructor
  · rintro ⟨m,p,hp,hm,hb,ht⟩
    obtain ⟨j,q,hq,hj,hb',ht'⟩ := residual hp
    exact ⟨j,q,hq,by omega,by omega,by omega⟩
  rintro ⟨m,p,hp,hm,hb,ht⟩
  obtain ⟨q,hq,hw⟩ := construct e hp
  refine ⟨_,q,hq,by omega,?_,?_⟩
  · rw [hw]
    change p.cost bcost + 3*1 + 7*1 ≤ b+10
    omega
  rw [hw]
  change p.cost notCost + 3*0 + 7*0 ≤ t
  omega

theorem exact (e : Vertex ⊕ Fin r ≃ Fin n) (U : Pool r) :
    poolCost (augment e U) = poolCost U + 10 := by
  apply le_antisymm
  · obtain ⟨p,hp⟩ := poolCost_spec U
    obtain ⟨q,hq,_⟩ := construct e hp
    exact poolCost_le q hq
  obtain ⟨p,hp⟩ := poolCost_spec (augment e U)
  obtain ⟨m,q,hq,hb,_⟩ := residual hp
  exact (Nat.add_le_add_right (poolCost_le q hq) _).trans hb


theorem right_free (e : Vertex ⊕ Fin r ≃ Fin n) :
    Voting.coordinates (right e) ⊆ inputs n := by
  rintro _ ⟨j,rfl⟩
  exact ⟨e (.inr j),rfl⟩

theorem batch (e : Vertex ⊕ Fin r ≃ Fin n) (U : Pool r) (N : ℕ) :
    batchCost (augment e U) N + N/2 ≤ batchCost U N + N*10 := by
  have hu : batchCost (extend e U) N ≤ batchCost U N :=
    (Voting.batch_substitution (right e) U N).trans
      (by rw [Slices.Lift.batch_inputs (right_free e),zero_add])
  have hb : batchCost {seven ∘ left e} N + N/2 ≤ N*10 := block_batch (blockEmbedding e) () N
  have hh := batch_add {seven ∘ left e} (extend e U) N
  rw [augment]
  omega

theorem maximum_union (S T : Pool n) :
    maximumPrice (S ∪ T) ≤ maximumPrice S + maximumPrice T := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained (S ∪ T)
  rw [← hp]
  apply le_trans _ (add_le_add (price_le_maximum p hb S) (price_le_maximum p hb T))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Voting.price_union p S T) (Nat.cast_nonneg b)

theorem price (e : Vertex ⊕ Fin r ≃ Fin n) (U : Pool r) :
    maximumPrice (augment e U) ≤ maximumPrice U + 19/2 := by
  have hp : (0:ℝ) ≥ maximumPrice (Voting.coordinates (right e)) := by
    apply (Voting.maximum_cost _).trans
    rw [← batchCost_one,Slices.Lift.batch_inputs (right_free e)]
    simp
  have hu : maximumPrice (extend e U) ≤ maximumPrice U :=
    (Voting.maximum_substitution (right e) U).trans (by linarith)
  have hb : maximumPrice {seven ∘ left e} ≤ 19/2 := by
    have hh : batchCost {seven ∘ left e} 2 + 2/2 ≤ 2*10 := block_batch (blockEmbedding e) () 2
    have hm : (batchCost {seven ∘ left e} 2 : ℝ) ≤ 19 := by
      exact_mod_cast (show batchCost {seven ∘ left e} 2 ≤ 19 by omega)
    linarith only [hm,two_pool_price {seven ∘ left e}]
  apply (maximum_union _ _).trans
  linarith only [hu,hb]

end QGCT.Gap.PairTests.Isolation
