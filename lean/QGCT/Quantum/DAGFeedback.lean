module

public import QGCT.Quantum.DAGCut

/-!
# Feedback and the number of communication rows of a DAG

For each wire w crossing from Alice to Bob, follow its dependencies backwards,
stopping at Bob's wires. Let r(w) count the distinct incoming wires reached.
The table of Alice's possible responses on w takes at most 2^r(w) bits,
regardless of her shared computation. The collection of those tables
determines the full communication row.

For directed Hamiltonian cycle the embedded random access problem forces
the sum of those costs to be at least the number of pairs across the cut.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits
open QGCT.BooleanSemantics

namespace QGCT.Quantum.DAGCut

variable {n : ℕ} {σ : Signature} {C : Circuit σ n 1} {D : Finset (Fin n)}

def remotePort (K : DAGCut C D) (w : Wire n C.size) : Finset ↥(K.ports false) :=
  if h : w ∈ K.ports false then {⟨w, h⟩} else ∅

/-- Bob's distinct source wires consulted by Alice's local evaluation of w.
The recursion stops at the first remote wire on each path. -/
def feedback (K : DAGCut C D) : Wire n C.size → Finset ↥(K.ports false)
  | .input i => if K.owner (.input i) then ∅ else K.remotePort (.input i)
  | .gate k => if K.alice k then univ.biUnion
      (fun j => K.feedback ((C.program.lines k).wires j)) else K.remotePort (.gate k)
termination_by w => w.rank
decreasing_by exact C.program.rank_lt_of_lines_eq k rfl j

private lemma remote_congr (K : DAGCut C D) (w : Wire n C.size) (a b : K.Message false)
    (h : ∀ u ∈ K.remotePort w, a u = b u) : K.remote a w = K.remote b w := by
  by_cases hw : w ∈ K.ports false
  · exact (show K.remote a w = a ⟨w, hw⟩ by simp [remote, hw]).trans
      ((h _ (by simp [remotePort, hw])).trans (by simp [remote, hw]))
  · simp [remote, hw]

/-- Remote assignments agreeing on the reached wires give the same reply. -/
theorem localValue_congr_feedback (K : DAGCut C D) (I : Interpretation σ Bool)
    (x : BitString n) (a b : K.Message false) (w : Wire n C.size)
    (h : ∀ u ∈ K.feedback w, a u = b u) :
    K.localValue I true x a w = K.localValue I true x b w := by
  cases w with
  | input i =>
    rw [feedback] at h
    rw [localValue, localValue]
    by_cases hi : K.owner (.input i) = true
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi] at h
      rw [ite_eq_right hi, ite_eq_right hi]
      exact K.remote_congr _ _ _ h
  | gate k =>
    rw [feedback] at h
    rw [localValue, localValue]
    by_cases hk : K.alice k = true
    · rw [ite_eq_left hk] at h
      rw [ite_eq_left hk, ite_eq_left hk]
      congr 1
      funext j
      apply K.localValue_congr_feedback I x a b _
      exact fun u hu => h u (mem_biUnion.mpr ⟨j, mem_univ _, hu⟩)
    · rw [ite_eq_right hk] at h
      rw [ite_eq_right hk, ite_eq_right hk]
      exact K.remote_congr _ _ _ h
termination_by w.rank
decreasing_by subst w; exact C.program.rank_lt_of_lines_eq k rfl j

/-- One Boolean lookup table per outgoing source wire. -/
abbrev ReplyTables (K : DAGCut C D) :=
  (w : ↥(K.ports true)) → (↥(K.feedback w.val) → Bool) → Bool

/-- Fill in unqueried remote values arbitrarily to compute a table entry. -/
def tables (K : DAGCut C D) (I : Interpretation σ Bool) (x : BitString n) : K.ReplyTables :=
  fun w b => K.localValue I true x
    (fun u => if h : u ∈ K.feedback w.val then b ⟨u, h⟩ else false) w.val

lemma tables_lookup (K : DAGCut C D) (I : Interpretation σ Bool) (x : BitString n)
    (w : ↥(K.ports true)) (a : K.Message false) :
    K.tables I x w (fun u => a u.val) = K.reply I true x a w := by
  apply K.localValue_congr_feedback
  intro u hu
  simp [hu]

lemma reply_eq_of_tables_eq (K : DAGCut C D) (I : Interpretation σ Bool)
    {x y : BitString n} (h : K.tables I x = K.tables I y) :
    K.reply I true x = K.reply I true y := by
  funext a w
  rw [← K.tables_lookup, ← K.tables_lookup I y, h]

/-- The number of bits occupied by the response tables. -/
def tableBits (K : DAGCut C D) : ℕ := ∑ w : ↥(K.ports true), 2 ^ (K.feedback w.val).card

theorem card_replyTables (K : DAGCut C D) : Fintype.card K.ReplyTables = 2 ^ K.tableBits := by
  unfold ReplyTables tableBits
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, prod_pow_eq_pow_sum]

theorem tableBits_le (K : DAGCut C D) {r : ℕ}
    (h : ∀ w ∈ K.ports true, (K.feedback w).card ≤ r) :
    K.tableBits ≤ (K.ports true).card * 2 ^ r := by
  unfold tableBits
  have he : (K.ports true).card * 2 ^ r = ∑ _ : ↥(K.ports true), 2 ^ r := by simp
  rw [he]
  exact sum_le_sum fun w _ => Nat.pow_le_pow_right (by decide) (h _ w.property)

theorem tableBits_le_bandwidth (K : DAGCut C D) :
    K.tableBits ≤ (K.ports true).card * 2 ^ (K.ports false).card := by
  apply K.tableBits_le
  exact fun w _ => (card_le_univ _).trans_eq (Fintype.card_coe _)

private def extendBits (S : Finset (Fin n)) (x : ↥S → Bool) : BitString n :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else false

private theorem split_extend (S : Finset (Fin n)) (f : BooleanFunction n)
    (x : ↥S → Bool) (y : ↥(Sᶜ) → Bool) :
    f (mix S (extendBits S x) (extendBits Sᶜ y)) = splitRelation S f x y := by
  rw [← splitRelation_mix S f (extendBits S x) (extendBits Sᶜ y)]
  have hs (A : Finset (Fin n)) (v : ↥A → Bool) : (fun i : ↥A => extendBits A v i) = v := by
    funext i
    simp [extendBits, i.property]
  rw [hs, hs]

/-- The number of distinct rows is bounded by the capacity of the individual
outgoing reply tables, even when each crossing wire has arbitrary fanout. -/
theorem rows_le (K : DAGCut C D) {I : Interpretation σ Bool} {f : BooleanFunction n}
    (hc : C.Computes I (single f)) :
    Fintype.card (Set.range (splitRelation D f)) ≤ 2 ^ K.tableBits := by
  have hs (r : Set.range (splitRelation D f)) : ∃ x, splitRelation D f x = r.val := r.property
  choose x hx using hs
  rw [← K.card_replyTables]
  apply Fintype.card_le_of_injective (fun r => K.tables I (extendBits D (x r)))
  intro r t he
  apply Subtype.ext
  rw [← hx, ← hx]
  funext y
  have h := K.eval_eq_of_reply_eq I (K.reply_eq_of_tables_eq I he) (extendBits Dᶜ y)
  rw [hc, hc, single_apply, single_apply, split_extend D f (x r) y, split_extend D f (x t) y] at h
  exact h

/-- A Boolean INDEX restriction lower-bounds the sum of response-table sizes. -/
theorem index_le {J : Type*} [Fintype J] [DecidableEq J] (K : DAGCut C D)
    {I : Interpretation σ Bool} {f : BooleanFunction n} (hc : C.Computes I (single f))
    (x : (J → Bool) → (↥D → Bool)) (y : J → (↥(Dᶜ) → Bool))
    (h : ∀ d j, splitRelation D f (x d) (y j) = d j) : Fintype.card J ≤ K.tableBits := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply le_trans _ (K.rows_le hc)
  rw [← Fintype.card_bool, ← Fintype.card_fun]
  apply Fintype.card_le_of_injective (fun d => Set.rangeFactorization (splitRelation D f) (x d))
  intro d e he
  funext j
  exact (h d j).symm.trans ((congrFun (congrArg Subtype.val he) (y j)).trans (h e j))

variable {m : ℕ}

/-- Every gate assignment across a row cut of a directed Hamiltonian DAG
has at least |S| times |Sᶜ| bits of feedback-dependent response tables. -/
theorem hamiltonian_feedback {C : Circuit σ (m * m) 1} {S : Finset (Fin m)}
    (K : DAGCut C (rowSplit S)) {I : Interpretation σ Bool}
    (hc : C.Computes I (single (directedHamiltonian m))) :
    S.card * Sᶜ.card ≤ ∑ w : ↥(K.ports true), 2 ^ (K.feedback w.val).card := by
  obtain ⟨x, y, h⟩ := exists_hamiltonian_index S
  simpa only [Fintype.card_prod, Fintype.card_coe, tableBits] using K.index_le hc x y h

/-- With at most r relevant feedback sources per outgoing wire, Alice needs
at least |S| times |Sᶜ| divided by 2^r distinct outgoing wires. -/
theorem hamiltonian_local_bandwidth {C : Circuit σ (m * m) 1} {S : Finset (Fin m)}
    (K : DAGCut C (rowSplit S)) {I : Interpretation σ Bool}
    (hc : C.Computes I (single (directedHamiltonian m))) {r : ℕ}
    (hr : ∀ w ∈ K.ports true, (K.feedback w).card ≤ r) :
    S.card * Sᶜ.card ≤ (K.ports true).card * 2 ^ r :=
  (K.hamiltonian_feedback hc).trans (K.tableBits_le hr)

theorem hamiltonian_bandwidth {C : Circuit σ (m * m) 1} {S : Finset (Fin m)}
    (K : DAGCut C (rowSplit S)) {I : Interpretation σ Bool}
    (hc : C.Computes I (single (directedHamiltonian m))) :
    S.card * Sᶜ.card ≤ (K.ports true).card * 2 ^ (K.ports false).card :=
  (K.hamiltonian_feedback hc).trans K.tableBits_le_bandwidth

/-- For a one-directional cut all Alice's crossing values are fixed by her
input alone. There must therefore be quadratically many at balanced rows. -/
theorem hamiltonian_one_way {C : Circuit σ ((2 * m) * (2 * m)) 1}
    {S : Finset (Fin (2 * m))} (K : DAGCut C (rowSplit S)) {I : Interpretation σ Bool}
    (hc : C.Computes I (single (directedHamiltonian (2 * m))))
    (hS : S.card = m) (h0 : K.ports false = ∅) :
    m ^ 2 ≤ (K.ports true).card := by
  have h := K.hamiltonian_bandwidth hc
  rw [card_compl, Fintype.card_fin, hS, show 2 * m - m = m by omega, ← sq, h0,
    card_empty, pow_zero, mul_one] at h
  exact h

end QGCT.Quantum.DAGCut
