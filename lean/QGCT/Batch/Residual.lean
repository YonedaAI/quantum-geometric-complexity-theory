module

public import QGCT.Batch.Core

/-!
# Coverage bounds after paying for a shared support

Fix any set `E` of gate outputs. We only charge a coverage history for
its entries outside `E`. The deduction rules still require the operands of
each gate in `E`, so this discount cannot introduce an unsupported wire.

A set of exceptional functions may use completely different producers in
different pools. If every exceptional function requires at least `L`
additional gate outputs, the residual coverage price can be capped at `L`.
An exceptional function can then be charged just one unit at any of its
producers, independently of the producer chosen.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n D d L N c : ℕ} {R : Rules (Pool n)} {t x : BooleanFunction n}
  {E S T B : Pool n}

/-- A derivation paying only for outputs not already in `E`. -/
def Within (E S : Pool n) (x : BooleanFunction n) (d : ℕ) : Prop :=
  ∃ W : Pool n, (W \ E).ncard ≤ d ∧ Derives S W x

theorem Within.empty : Within ∅ S x d ↔ CheapFrom S x d := by
  simp [Within, CheapFrom]

theorem Within.mono (h : Within E S x d) (he : E ⊆ T) : Within T S x d := by
  obtain ⟨W, hw, hu⟩ := h
  exact ⟨W, (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right he)).trans hw, hu⟩

theorem Within.extend (h : Within E S x d) :
    ∃ U : Pool n, E ⊆ U ∧ U.ncard ≤ E.ncard + d ∧ Derives S U x := by
  obtain ⟨W, hw, hu⟩ := h
  have hs : W ⊆ E ∪ W \ E := by
    intro y hy
    by_cases he : y ∈ E
    · exact Or.inl he
    exact Or.inr ⟨hy, he⟩
  exact ⟨_, Set.subset_union_left, (Set.ncard_union_le E (W \ E)).trans
    (Nat.add_le_add_left hw _), hu.mono hs⟩

/-- No work bound is imposed on exceptional functions. -/
theorem residual_template (t : BooleanFunction n)
    (h : ∀ x ∉ B, Within E (common R x) x d) :
    ∃ H : Template t (Set.univ : Pool n).ncard,
      (∀ y U, Adds R y U → H.deps y ⊆ U) ∧
      ∀ y ∉ B, (H.work y \ E).ncard ≤ d := by
  let D := fun x => if x ∈ inputs n then ∅ else common R x
  have ht (x : BooleanFunction n) : ∃ W : Pool n,
      (x ∈ inputs n → W = ∅) ∧ (x ∉ B → (W \ E).ncard ≤ d) ∧ Derives (D x) W x := by
    by_cases hx : x ∈ inputs n
    · exact ⟨∅, fun _ => rfl, by simp, Derives.input hx⟩
    by_cases he : x ∈ B
    · exact ⟨Set.univ, fun hu => (hx hu).elim, fun hu => (hu he).elim,
        (Derives.univ x).context (Set.empty_subset _)⟩
    obtain ⟨W, hw, hu⟩ := h x he
    exact ⟨W, fun hu => (hx hu).elim, fun _ => hw, by simpa only [D, ite_eq_right hx] using hu⟩
  choose W hw hu hv using ht
  let H : Template t (Set.univ : Pool n).ncard :=
    ⟨D, W, fun x hx => ⟨by simp [D, hx], hw x hx⟩, fun x _ => hv x,
      fun _ _ => Set.ncard_le_ncard (Set.subset_univ _)⟩
  refine ⟨H, fun y U hy => ?_, hu⟩
  change D y ⊆ U
  unfold D
  split
  · exact Set.empty_subset _
  exact hy.common_subset

namespace Template

variable (H : Template t D) (E : Pool n) (L : ℕ)

def residual (S : Pool n) : ℕ := min L (H.shadow S \ E).ncard

theorem residual_mono : Monotone (H.residual E L) :=
  fun _ _ h => min_le_min le_rfl (Set.ncard_le_ncard
    (Set.sdiff_subset_sdiff_left (H.shadow_mono h)))

theorem residual_square (S T : Pool n) :
    H.residual E L (S ∪ T) + H.residual E L (S ∩ T) ≤
      H.residual E L S + H.residual E L T := by
  have hl : H.shadow (S ∩ T) \ E ⊆ H.shadow S \ E :=
    Set.sdiff_subset_sdiff_left (H.shadow_mono Set.inter_subset_left)
  have hr : H.shadow (S ∩ T) \ E ⊆ H.shadow T \ E :=
    Set.sdiff_subset_sdiff_left (H.shadow_mono Set.inter_subset_right)
  have h₁ := Set.ncard_le_ncard (Set.subset_inter hl hr)
  have h₂ := Set.ncard_union_add_ncard_inter (H.shadow S \ E) (H.shadow T \ E)
  have h₃ := Set.ncard_le_ncard hl
  have h₄ := Set.ncard_le_ncard hr
  unfold residual
  rw [shadow_union, Set.union_sdiff_distrib]
  omega

theorem residual_free : H.residual E L (inputs n) = 0 := by
  have he : H.shadow (inputs n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨x, hx, h⟩
    rw [H.history_free hx] at h
    exact h
  simp [residual, he]

theorem residual_internal (hx : x ≠ t) (h : H.deps x ⊆ S) (hd : (H.work x \ E).ncard ≤ d) :
    H.residual E L (insert x S) ≤ H.residual E L S + d := by
  have hi := Set.union_subset (H.history_step hx h)
    (show H.shadow S ⊆ H.work x ∪ H.shadow S from Set.subset_union_right)
  have ht := Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left (t := E) hi)
  rw [Set.union_sdiff_distrib (s := H.work x)] at ht
  have hu := Set.ncard_union_le (H.work x \ E) (H.shadow S \ E)
  unfold residual
  rw [shadow_insert]
  omega

variable {E L}

theorem residual_exceptional (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) (he : applyGate o v = x)
    (h : ¬ Within E ∅ x L) :
    H.residual E (L + 1) (insert x S) ≤ H.residual E (L + 1) S + 1 := by
  have hm : Derives ∅ (insert x (H.shadow S)) (applyGate o v) :=
    Derives.gate o v (he.symm ▸ Set.mem_insert _ _)
      (fun i => (H.shadow_derives (hv i)).mono (Set.subset_insert _ _))
  rw [he] at hm
  have hu : L < (insert x (H.shadow S) \ E).ncard :=
    lt_of_not_ge fun hl => h ⟨_, hl, hm⟩
  have hs : insert x (H.shadow S) \ E ⊆ insert x (H.shadow S \ E) := by
    rintro y ⟨hy, hn⟩
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨hy, hn⟩
  have ht := (Set.ncard_le_ncard hs).trans (Set.ncard_insert_le _ _)
  unfold residual
  omega

theorem residual_full (h : ¬ Within E ∅ t L) :
    H.residual E (L + 1) {t} = L + 1 := by
  apply min_eq_left
  exact Nat.succ_le_of_lt (lt_of_not_ge fun hl => h ⟨_, hl, H.shadow_derives rfl⟩)

def residualLoad (E : Pool n) (L : ℕ) (A : Multiset (Pool n)) :=
  (A.map (H.residual E L)).sum

theorem residualLoad_add (E : Pool n) (L : ℕ) (A B : Multiset (Pool n)) :
    H.residualLoad E L (A + B) = H.residualLoad E L A + H.residualLoad E L B := by
  simp [residualLoad]

theorem residual_move (hd : 1 ≤ d) (hr : R ⊆ rules n)
    (ht : t ∈ B) (h : ∀ y U, Adds R y U → H.deps y ⊆ U)
    (hw : ∀ y ∉ B, (H.work y \ E).ncard ≤ d)
    (hb : ∀ y ∈ B, ¬ Within E ∅ y L) (m : Move (Pool n)) (hm : m ∈ R) :
    H.residualLoad E (L + 1) m.give ≤ H.residualLoad E (L + 1) m.take + d * m.cost := by
  rcases (mem_rules _).mp (hr hm) with
    rfl | ⟨A, B, hu, rfl⟩ | ⟨A, B, rfl⟩ | ⟨A, o, v, hv, rfl⟩
  · simp [residualLoad, seed, H.residual_free]
  · simpa [residualLoad, discard] using H.residual_mono E (L + 1) hu
  · simpa [exchange, residualLoad, Multiset.map_add, Multiset.sum_add] using
      H.residual_square E (L + 1) A B
  · simp only [gate, residualLoad, Multiset.map_singleton, Multiset.sum_singleton, Nat.mul_one]
    by_cases ha : applyGate o v ∈ A
    · rw [Set.insert_eq_of_mem ha]
      omega
    by_cases he : applyGate o v ∈ B
    · exact (H.residual_exceptional o v hv rfl (hb _ he)).trans (Nat.add_le_add_left hd _)
    exact H.residual_internal E (L + 1) (fun eq => he (eq.symm ▸ ht)) (h _ _ ⟨ha, hm⟩) (hw _ he)

theorem residual_run (hd : 1 ≤ d) (hr : R ⊆ rules n)
    (ht : t ∈ B) (h : ∀ y U, Adds R y U → H.deps y ⊆ U)
    (hw : ∀ y ∉ B, (H.work y \ E).ncard ≤ d)
    (hb : ∀ y ∈ B, ¬ Within E ∅ y L)
    {A Z : Multiset (Pool n)} (u : Run R A Z c) :
    H.residualLoad E (L + 1) Z ≤ H.residualLoad E (L + 1) A + d*c := by
  induction u with
  | refl => simp
  | cons m hm Z _ ih =>
    rw [residualLoad_add] at ih
    rw [residualLoad_add, Nat.mul_add]
    have he := H.residual_move hd hr ht h hw hb m hm
    omega

end Template

/-- One of the exceptional functions can be paid for at a cost of at most
`d` times the observed average batch cost, rounded down. -/
theorem affordable_exception (hd : 1 ≤ d) (hr : R ⊆ rules n) (hn : 0 < N)
    (ht : t ∈ B) (h : ∀ x ∉ B, Within E (common R x) x d)
    (u : Run R (N • {∅}) (N • {{t}}) c) :
    ∃ x ∈ B, Within E ∅ x (d*c/N) := by
  by_contra! hb
  obtain ⟨H, hu, hw⟩ := residual_template t h
  have he := H.residual_run hd hr ht hu hw hb u
  have hz : H.residual E (d*c/N + 1) ∅ = 0 :=
    Nat.eq_zero_of_le_zero ((H.residual_mono E _ (Set.empty_subset _)).trans (H.residual_free E _).le)
  simp only [Template.residualLoad, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton,
    Multiset.sum_singleton, nsmul_eq_mul, Nat.cast_id, hz, H.residual_full (hb t ht),
    mul_zero, zero_add] at he
  rw [Nat.mul_comm N] at he
  exact ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (d*c/N))).not_ge he

end QGCT.Batch
