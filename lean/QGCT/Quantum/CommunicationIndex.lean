module

public import QGCT.Quantum.CommunicationRows

/-!
# Random access to a table inside directed Hamiltonian cycle

Take one cyclic permutation on each side of a partition by rows. Alice keeps
her cycle and stores a table of arbitrary bits in the edges from her vertices
to Bob's vertices. Bob can ask for a single bit by redirecting one of his
edges to Alice's side. This forces exactly the requested crossing back.

Consequently, an exact one-way quantum protocol must distinguish all possible
tables, even with prior entanglement and arbitrary joint measurements. The
statement concerns communication across the specified cut.
-/

@[expose] public section

noncomputable section

open Cslib Equiv Equiv.Perm Finset
open Cslib.ForMathlib.Equiv.Perm (matrixBits matrixBits_finProdFinEquiv)
open QGCT.BooleanSemantics

namespace QGCT.Quantum

section Cycles

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma sameCycle_of_eqOn {S : Finset V} {f g : Perm V}
    (hf : f.IsCycleOn S) (he : ∀ i ∈ S, f i = g i) {i j : V}
    (hi : i ∈ S) (hj : j ∈ S) : g.SameCycle i j := by
  obtain ⟨n, rfl⟩ := (hf.2 hi hj).exists_nat_pow_eq
  clear hj
  induction n with
  | zero =>
    rw [pow_zero, one_apply]
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, he]
    · exact ih.apply_right
    · exact (hf.1.mapsTo.perm_pow n) hi

/-- Choose a base permutation with one orbit on each nonempty side.
Every swap of two successors across the cut joins the orbits. -/
theorem exists_joinable_cycles (S : Finset V) :
    ∃ σ : Perm V, ∀ i ∈ S, ∀ j ∈ Sᶜ, (σ * swap i j).IsCycleOn Set.univ := by
  obtain ⟨f, hf, hf'⟩ := S.exists_cycleOn
  obtain ⟨g, hg, hg'⟩ := Sᶜ.exists_cycleOn
  let σ := f * g
  have hl (x : V) (hx : x ∈ S) : f x = σ x := by
    have hgx : g x = x := by
      by_contra h
      exact mem_compl.mp (hg' (mem_supportFinset_iff.mpr h)) hx
    simp [σ, hgx]
  have hr (x : V) (hx : x ∈ Sᶜ) : g x = σ x := by
    change g x = f (g x)
    by_contra h
    exact mem_compl.mp (hg.1.mapsTo hx) (hf' (mem_supportFinset_iff.mpr (Ne.symm h)))
  refine ⟨σ, fun i hi j hj => ?_⟩
  have hne : ¬ σ.SameCycle i j := by
    intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have hmem (k : ℕ) : (σ ^ k) i ∈ S := by
      induction k with
      | zero => simpa using hi
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, ← hl _ ih]
        exact hf.1.mapsTo ih
    exact mem_compl.mp hj (hn ▸ hmem n)
  have hjoin := sameCycle_mul_swap_of_not_sameCycle hne
  have hall (x : V) : (σ * swap i j).SameCycle i x := by
    by_cases hx : x ∈ S
    · exact sameCycle_mul_swap_of_sameCycle hne (sameCycle_of_eqOn hf hl hi hx)
    · apply hjoin.trans
      rw [swap_comm i j]
      exact sameCycle_mul_swap_of_sameCycle (fun h => hne h.symm)
        (sameCycle_of_eqOn hg hr hj (mem_compl.mpr hx))
  exact ⟨Set.bijOn_univ.mpr (σ * swap i j).bijective,
    fun x _ y _ => (hall x).symm.trans (hall y)⟩

end Cycles

variable {m n b : ℕ} {S : Finset (Fin m)} {σ : Perm (Fin m)}

/-- Alice's fixed cycle edges, plus precisely the table entries equal to one.
The bit at (i,j) controls the edge from i to the ordinary successor of j. -/
def tableGraph (S : Finset (Fin m)) (σ : Perm (Fin m)) (d : (↥S × ↥(Sᶜ)) → Bool) :
    BitString (m * m) :=
  fun k =>
    let x := (finProdFinEquiv.symm k).1
    let y := σ.symm (finProdFinEquiv.symm k).2
    if hx : x ∈ S then
      if hy : y ∈ Sᶜ then d (⟨x, hx⟩, ⟨y, hy⟩) else decide (x = y)
    else false

private lemma tableGraph_left (d : (↥S × ↥(Sᶜ)) → Bool) (y : BitString (m * m))
    {i j : Fin m} (hi : i ∈ S) (hj : j ∈ S) :
    mix (rowSplit S) (tableGraph S σ d) y (finProdFinEquiv (i, σ j)) =
      decide (i = j) := by
  simp only [mix, rowSplit, tableGraph, mem_filter, mem_univ, true_and,
    Equiv.symm_apply_apply, hi, mem_compl, hj, not_true_eq_false, ↓reduceIte, ↓reduceDIte]

private lemma tableGraph_right (d : (↥S × ↥(Sᶜ)) → Bool) (y : BitString (m * m))
    (i : ↥S) (j : ↥(Sᶜ)) :
    mix (rowSplit S) (tableGraph S σ d) y (finProdFinEquiv (i.val, σ j.val)) =
      d (i, j) := by
  simp only [mix, rowSplit, tableGraph, mem_filter, mem_univ, true_and,
    Equiv.symm_apply_apply, i.property, j.property, ↓reduceIte, ↓reduceDIte]

private lemma query_row {τ : Perm (Fin m)} {x : BitString (m * m)} {i j : Fin m}
    (hi : i ∉ S) :
    mix (rowSplit S) x (matrixBits τ) (finProdFinEquiv (i, j)) = true ↔ τ i = j := by
  simp only [mix, rowSplit, matrixBits_finProdFinEquiv, mem_filter, mem_univ, true_and,
    Equiv.symm_apply_apply, hi, ↓reduceIte, decide_eq_true_eq]

/-- Bob redirects the edge out of j to the ordinary successor of i.
Every spanning permutation then uses the edge out of i to the successor of j.
If this edge is present, the corresponding swap produces a single cycle. -/
theorem directedHamiltonian_index (d : (↥S × ↥(Sᶜ)) → Bool) (i : ↥S) (j : ↥(Sᶜ))
    (hσ : (σ * swap i.val j.val).IsCycleOn Set.univ) :
    directedHamiltonian m (mix (rowSplit S) (tableGraph S σ d)
      (matrixBits (σ * swap i.val j.val))) = d (i, j) := by
  have hj := mem_compl.mp j.property
  have hji : j.val ≠ i.val := fun he => hj (he.symm ▸ i.property)
  apply Bool.eq_iff_iff.mpr
  rw [directedHamiltonian_iff]
  constructor
  · rintro ⟨π, _, hπ⟩
    have hb (k : Fin m) (hk : k ∉ S) : (σ * swap i.val j.val) k = π k :=
      (query_row hk).mp (hπ k)
    have hjπ : σ i.val = π j.val := by simpa using hb _ hj
    obtain ⟨k, hk⟩ := σ.surjective (π i.val)
    have hki : k ≠ i.val := by
      rintro rfl
      exact hji (π.injective (hjπ.symm.trans hk))
    have hkS : k ∉ S := by
      intro h
      have he := hπ i.val
      rw [← hk, tableGraph_left d _ i.property h] at he
      exact hki (of_decide_eq_true he).symm
    have hkj : k = j.val := by
      by_contra hne
      have he := hb k hkS
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hki hne] at he
      exact hki (π.injective (he.symm.trans hk))
    have hiπ := hπ i.val
    rw [← hk, hkj, tableGraph_right d _ i j] at hiπ
    exact hiπ
  · intro hd
    refine ⟨σ * swap i.val j.val, hσ, fun k => ?_⟩
    by_cases hk : k ∈ S
    · by_cases hki : k = i.val
      · rw [hki, Perm.mul_apply, swap_apply_left, tableGraph_right d _ i j]
        exact hd
      · have hkj : k ≠ j.val := fun he => hj (he ▸ hk)
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne hki hkj, tableGraph_left d _ hk hk]
        simp
    · exact (query_row hk).mpr rfl

/-- The communication matrix contains the entire Boolean indexing problem.
This also covers an empty side, when the index type has no elements. -/
theorem exists_hamiltonian_index (S : Finset (Fin m)) :
    ∃ (x : ((↥S × ↥(Sᶜ)) → Bool) → (↥(rowSplit S) → Bool))
      (y : (↥S × ↥(Sᶜ)) → (↥((rowSplit S)ᶜ) → Bool)),
      ∀ d u, splitRelation (rowSplit S) (directedHamiltonian m) (x d) (y u) = d u := by
  obtain ⟨σ, hσ⟩ := exists_joinable_cycles S
  refine ⟨fun d k => tableGraph S σ d k,
    fun u k => matrixBits (σ * swap u.1.val u.2.val) k, ?_⟩
  rintro d ⟨i, j⟩
  exact (splitRelation_mix _ _ _ _).trans
    (directedHamiltonian_index d i j (hσ i.val i.property j.val j.property))

variable {A M B : Type*} [Fintype A] [Fintype M] [Fintype B] [DecidableEq M] [DecidableEq B]

/-- Exact decoding requires distinct orthogonal received supports for all
tables, with the bound independent of the dimension of Alice's workspace. -/
theorem hamiltonian_index_packing {P : SplitProtocol (rowSplit S) A M B}
    (hP : P.Exact (splitRelation (rowSplit S) (directedHamiltonian m))) :
    2 ^ (S.card * Sᶜ.card) ≤ min (Fintype.card M ^ 2) (Fintype.card M * Fintype.card B) := by
  obtain ⟨x, y, h⟩ := exists_hamiltonian_index S
  have hinj : Function.Injective
      (fun d => splitRelation (rowSplit S) (directedHamiltonian m) (x d)) := by
    intro d e he
    funext u
    exact (h d u).symm.trans ((congrFun he (y u)).trans (h e u))
  rw [card_compl, Fintype.card_fin]
  simpa [Fintype.card_fun] using hP.row_packing x hinj

/-- At a balanced partition of 2n vertices, arbitrary prior entanglement
still requires at least n²/2 qubits in one exact message from Alice to Bob. -/
theorem hamiltonian_balanced_qubits {S : Finset (Fin (2 * n))}
    {P : SplitProtocol (rowSplit S) A (BitString b) B}
    (hP : P.Exact (splitRelation (rowSplit S) (directedHamiltonian (2 * n))))
    (hS : S.card = n) : n ^ 2 ≤ 2 * b := by
  have h := (hamiltonian_index_packing hP).trans (min_le_left _ _)
  have hSc : Sᶜ.card = n := by rw [card_compl, Fintype.card_fin, hS]; omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [hSc, hS] at h
  simpa [BitString, Fintype.card_fun, ← pow_mul, mul_comm b 2, ← sq] using h

/-- Without prior entanglement, all n² bits must fit in the message. -/
theorem hamiltonian_balanced_unassisted_qubits {S : Finset (Fin (2 * n))}
    {P : SplitProtocol (rowSplit S) A (BitString b) Unit}
    (hP : P.Exact (splitRelation (rowSplit S) (directedHamiltonian (2 * n))))
    (hS : S.card = n) : n ^ 2 ≤ b := by
  have h := (hamiltonian_index_packing hP).trans (min_le_right _ _)
  have hSc : Sᶜ.card = n := by rw [card_compl, Fintype.card_fin, hS]; omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [hSc, hS] at h
  simpa [BitString, Fintype.card_fun, ← sq] using h

end QGCT.Quantum
