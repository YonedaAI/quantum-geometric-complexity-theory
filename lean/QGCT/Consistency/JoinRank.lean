module

public import QGCT.Consistency.MaskProfiles

/-!
# Rejection after concatenation forces the full inclusion matrix

Take one fixed family of exclusion clauses indexed by binary words
of length r. A side contains a positive dummy unit repeated h+1 times
and the clauses indexed by one mask. Concatenating two sides removes
the union of their masks. Every entry is an actual program report on
canonical inputs. No verifications are substituted.

A fixed count of clauses already contains anti-diagonal slices of
binomial rank. A deficit in one such slice forces a burst at exactly
that clause count.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Reflection

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization Matrix

variable {α ι κ K : Type*} [Field K]


variable {r h : ℕ}
open QGCT.Catalog.Split

def names (r : ℕ) : Fin r → ℕ := fun i => i.val + 1

def block (s : Finset (BitString r)) : Formula := s.toList.map (clauseAt (names r))

def side (h : ℕ) (s : Finset (BitString r)) : Word :=
  encCNF (pad (h+1) ++ block s)

def chain (h : ℕ) (s t : Finset (BitString r)) := side h s ++ side h t

theorem parse_chain (h : ℕ) (s t : Finset (BitString r)) :
    formula (chain h s t) = (pad (h+1) ++ block s) ++ (pad (h+1) ++ block t) := by
  rw [chain,side,side,← concat,decode]

theorem block_eval (s : Finset (BitString r)) (τ : ℕ → Bool) :
    CNF.eval τ (block s) = true ↔ project (names r) τ ∉ s := by
  have he : block s = require (names r) sᶜ := by rw [require,compl_compl]; rfl
  rw [he,allowed,mem_compl]

theorem chain_reject (h : ℕ) (s t : Finset (BitString r)) :
    chain h s t ∉ Prefix.sat.language ↔ s ∪ t = univ := by
  rw [eq_univ_iff_forall]
  rw [semantics,parse_chain]
  simp only [CNF.eval_append,Bool.and_eq_true,block_eval,mem_union]
  constructor
  · intro hn a
    by_contra! ha
    let τ := fun v : ℕ => if hi : v-1 < r ∧ 0 < v then a ⟨v-1,hi.1⟩ else true
    have hv : project (names r) τ = a := by ext i; simp [project,names,τ]
    have hp : CNF.eval τ (pad (h+1)) = true := eval_pad _ (by simp [τ]) _
    exact hn ⟨τ,⟨hp,hv.symm ▸ ha.1⟩,hp,hv.symm ▸ ha.2⟩
  rintro hall ⟨τ,⟨_,hs⟩,_,ht⟩
  exact (hall (project _ τ)).elim hs ht

theorem chain_active (h : ℕ) (s t : Finset (BitString r)) :
    Duplicate.Active (2*(h+1)+s.card+t.card) (chain h s t) := by
  unfold Duplicate.Active Duplicate.clauses Duplicate.slots
  rw [parse_chain]
  constructor
  · simp only [List.length_append,pad,List.length_replicate,block,List.length_map,length_toList]
    omega
  rw [CNF.length_vars,pad,List.replicate_succ,List.cons_append,List.cons_append,
    List.map_cons,List.sum_cons,List.length_singleton]
  omega

theorem row_size (p : Fin r → ℕ) (a : BitString r) :
    (delimit (code (clauseAt p a))).length = 1+∑ i, delta (encNat (p i)).length := by
  induction r with
  | zero => rw [Fin.sum_univ_zero]; rfl
  | succ r ih =>
    rw [clauseAt,List.ofFn_succ,Width.cons_delimit,List.length_append,
      Width.unitWord_length,Fin.sum_univ_succ]
    specialize ih (fun i => p i.succ) (fun i => a i.succ)
    unfold clauseAt at ih
    rw [ih]
    dsimp only
    omega

def rowLength (r : ℕ) := 1+∑ i, delta (encNat (names r i)).length

theorem row_bound (r : ℕ) : rowLength r ≤ 1+r*(8*r.size+10) := by
  unfold rowLength
  refine Nat.add_le_add_left ?_ _
  calc
    _ ≤ ∑ _ : Fin r, (8*r.size+10) := by
      refine sum_le_sum fun i _ => ?_
      have hi : names r i ≤ r := i.isLt
      rw [delta,Encoding.encNat_apply,Nat.size_eq_bits_len]
      have := Nat.size_le_size hi
      omega
    _ = _ := by simp

theorem block_size (s : Finset (BitString r)) :
    (encCNF (block s)).length = s.card * rowLength r := by
  rw [block,← length_toList]
  induction s.toList with
  | nil => rw [List.length_nil,Nat.zero_mul]; rfl
  | cons a l ih =>
    rw [List.map_cons,clause_cons,List.length_append,row_size,ih,List.length_cons,Nat.succ_mul]
    exact Nat.add_comm _ _

theorem side_size (h : ℕ) (s : Finset (BitString r)) :
    (side h s).length = 11*(h+1) + s.card * rowLength r := by
  rw [side,concat,List.length_append,block_size,← middle,middle_length]

theorem chain_size (h : ℕ) (s t : Finset (BitString r)) :
    (chain h s t).length = 22*(h+1) + (s.card+t.card)*rowLength r := by
  rw [chain,List.length_append,side_size,side_size,Nat.add_mul]
  omega


abbrev Mask (r : ℕ) := Finset (BitString r)

def joined (K : Type*) [Field K] (F : Set Word) (h r : ℕ) : Matrix (Mask r) (Mask r) K :=
  Matrix.of fun s t => bit K (chain h s t ∉ F)

def Complete (F : Set Word) (h r : ℕ) :=
  ∀ s t : Mask r, Right F (chain h s t)

theorem joined_iff (K : Type*) [Field K] (F : Set Word) (h r : ℕ) :
    joined K F h r = cover (BitString r) (1:K) ↔ Complete F h r := by
  have hc (s t : Mask r) : cover (BitString r) (1:K) s t = bit K (s ∪ t = univ) := by
    by_cases hh : s ∪ t = univ <;> simp [cover,bit,hh]
  constructor
  · intro he s t
    have hh := congrFun (congrFun he s) t
    rw [hc] at hh
    exact not_iff_not.mp (((bit_iff K).mp hh).trans (chain_reject _ _ _).symm)
  intro he
  ext s t
  rw [hc]
  exact (bit_iff K).mpr ((not_congr (he _ _)).trans (chain_reject _ _ _))

theorem Complete.full (H : Complete F h r) (K : Type*) [Field K] :
    (joined K F h r).rank = 2^(2^r) := by
  rw [(joined_iff K _ _ _).mpr H,cover_rank _ one_ne_zero]
  simp [BitString]

theorem Complete.both (H : Complete F h r) {P Q : Matrix (Mask r) (Mask r) ℝ}
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (he : P-Q = joined ℝ F h r) :
    2^(2^r-1) ≤ P.rank ∧ 2^(2^r-1) ≤ Q.rank := by
  rw [(joined_iff ℝ _ _ _).mpr H] at he
  have hh := cover_signs hp hq one_ne_zero he (fun _ => false)
  simpa [BitString] using hh

theorem Complete.correction (H : Complete F h r)
    (hc : Correction (joined ℝ F h r) b) : 2^(2^r-1) ≤ b := by
  obtain ⟨Q,hq,hr,hp⟩ := hc
  exact (H.both hp hq (add_sub_cancel_right _ _)).2.trans hr

theorem exact_all (h r : ℕ) : Complete Prefix.sat.language h r := fun _ _ => Iff.rfl

theorem Tail.complete (H : Tail F h) (r : ℕ) : Complete F h r := by
  intro s t
  apply H
  rw [chain_size]
  omega

theorem failed (he : ¬ Complete F h r) :
    ∃ c, 2*(h+1) ≤ c ∧ c ≤ 2*(h+1)+2*2^r ∧ Duplicate.Burst F c := by
  unfold Complete at he
  push Not at he
  obtain ⟨s,t,hr⟩ := he
  have hs := card_le_univ s
  have ht := card_le_univ t
  simp only [BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hs ht
  exact ⟨_,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),by omega,
    (Duplicate.burst_iff _ _).mpr ⟨_,chain_active _ _ _,hr⟩⟩

theorem deficit (he : (joined K F h r).rank < 2^(2^r)) :
    ∃ c, 2*(h+1) ≤ c ∧ c ≤ 2*(h+1)+2*2^r ∧ Duplicate.Burst F c :=
  failed (h := h) (r := r) fun hh => he.ne (hh.full K)

theorem correction_deficit (hc : Correction (joined ℝ F h r) b) (hb : b < 2^(2^r-1)) :
    ∃ c, 2*(h+1) ≤ c ∧ c ≤ 2*(h+1)+2*2^r ∧ Duplicate.Burst F c :=
  failed (h := h) (r := r) fun hh => hb.not_ge (hh.correction hc)


/-- All masks of one cardinality. Rows will be their complements. -/
abbrev Slice (r k : ℕ) := ↥((univ : Mask r).powersetCard k)

theorem slice_card (r k : ℕ) : Fintype.card (Slice r k) = (2^r).choose k := by
  unfold Slice
  rw [Fintype.card_coe,card_powersetCard]
  simp [BitString]

theorem slice_count (s t : Slice r k) : s.valᶜ.card + t.val.card = 2^r := by
  have hs := (mem_powersetCard.mp s.property).2
  have ht := (mem_powersetCard.mp t.property).2
  have hu := card_le_univ s.val
  rw [card_compl]
  have hn : Fintype.card (BitString r) = 2^r := by simp [BitString]
  omega

theorem diagonal (s t : Slice r k) : s.valᶜ ∪ t.val = univ ↔ s = t := by
  rw [complement]
  constructor
  · intro hs
    apply Subtype.ext
    apply eq_of_subset_of_card_le hs
    exact ((mem_powersetCard.mp t.property).2.trans (mem_powersetCard.mp s.property).2.symm).le
  rintro rfl
  exact Subset.refl _

theorem slice_size (h : ℕ) (s t : Slice r k) :
    (chain h s.valᶜ t.val).length = 22*(h+1) + 2^r*rowLength r := by
  rw [chain_size,slice_count]

theorem slice_active (h : ℕ) (s t : Slice r k) :
    Duplicate.Active (2*(h+1)+2^r) (chain h s.valᶜ t.val) := by
  simpa only [Nat.add_assoc,slice_count s t] using chain_active h s.valᶜ t.val

def slice (K : Type*) [Field K] (F : Set Word) (h r k : ℕ) :
    Matrix (Slice r k) (Slice r k) K :=
  (joined K F h r).submatrix (fun i => i.valᶜ) Subtype.val

theorem slice_iff (K : Type*) [Field K] (F : Set Word) (h r k : ℕ) :
    slice K F h r k = 1 ↔ ∀ s t : Slice r k, Right F (chain h s.valᶜ t.val) := by
  have hi (s t : Slice r k) :
      (1 : Matrix (Slice r k) (Slice r k) K) s t = bit K (chain h s.valᶜ t.val ∉ Prefix.sat.language) := by
    simp only [Matrix.one_apply,bit,chain_reject,diagonal]
  constructor
  · intro he s t
    have hh := congrFun (congrFun he s) t
    rw [hi] at hh
    exact not_iff_not.mp ((bit_iff K).mp hh)
  intro he
  ext s t
  rw [hi]
  exact (bit_iff K).mpr (not_congr (he _ _))

theorem Complete.slice_rank (H : Complete F h r) (K : Type*) [Field K] (k : ℕ) :
    (slice K F h r k).rank = (2^r).choose k := by
  rw [(slice_iff K _ _ _ _).mpr (fun _ _ => H _ _),rank_one,slice_card]

theorem slice_deficit (he : (slice K F h r k).rank < (2^r).choose k) :
    Duplicate.Burst F (2*(h+1)+2^r) := by
  have hh : ¬ slice K F h r k = 1 := by
    intro hn
    rw [hn,rank_one,slice_card] at he
    exact Nat.lt_irrefl _ he
  rw [slice_iff] at hh
  push Not at hh
  obtain ⟨s,t,hst⟩ := hh
  exact (Duplicate.burst_iff _ _).mpr ⟨_,slice_active h s t,hst⟩

end QGCT.Consistency.Reflection
