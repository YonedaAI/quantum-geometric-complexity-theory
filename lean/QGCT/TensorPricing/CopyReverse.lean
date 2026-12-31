module

public import QGCT.TensorPricing.CopyCollision

/-!
# Exact reverse rank bounds and costs

Reindexing finite contexts by finite ordinals removes universe restrictions.
For a bijection of pairs of basis labels the reverse and forward optimal
costs are equal. For a one-way send that need only be injective, the precise
reverse rank multiplier is the largest retained fiber.
-/

@[expose] public section

set_option autoImplicit false

open Matrix

namespace QGCT.TensorPricing

variable {K A B C D H X Y E : Type*} [Field K] [Fintype A] [Fintype B] [PseudoMetricSpace E]

/-- Bring a finite context to the lowest universe, preserving both ranks. -/
theorem reindex_context [Fintype X] [Fintype Y] (T : Matrix (C × A) (D × B) K)
    (M : Matrix (A × X) (B × Y) K) :
    ∃ N : Matrix (A × Fin (Fintype.card X)) (B × Fin (Fintype.card Y)) K,
      N.rank = M.rank ∧ (applyProcess T N).rank = (applyProcess T M).rank := by
  let e := (Fintype.equivFin X).symm
  let k := (Fintype.equivFin Y).symm
  exact ⟨M.submatrix ((Equiv.refl A).prodCongr e) ((Equiv.refl B).prodCongr k),
    Matrix.rank_submatrix _ _ _,
    Matrix.rank_submatrix (applyProcess T M) ((Equiv.refl C).prodCongr e)
      ((Equiv.refl D).prodCongr k)⟩

theorem ReverseRankMultiplier.bound [Fintype X] [Fintype Y] {T : Matrix (C × A) (D × B) K}
    {d : ℕ} (hd : ReverseRankMultiplier T d) (M : Matrix (A × X) (B × Y) K) :
    M.rank ≤ d * (applyProcess T M).rank := by
  obtain ⟨N, hin, hout⟩ := reindex_context T M
  rw [← hin, ← hout]
  exact hd _ _ N

theorem mem_contextLosses [Fintype X] [Fintype Y] (a b : E) (T : Matrix (C × A) (D × B) K)
    (M : Matrix (A × X) (B × Y) K) (hin : 0 < M.rank) (hout : 0 < (applyProcess T M).rank) :
    twoSitePrice a b M - twoSitePrice a b (applyProcess T M) ∈ contextLosses a b T := by
  obtain ⟨N, hi, ho⟩ := reindex_context T M
  refine ⟨_, _, inferInstance, inferInstance, N, hi.symm ▸ hin, ho.symm ▸ hout, ?_⟩
  simp only [twoSitePrice, hi, ho]

/-- An extremal input of rank `d` giving output rank one certifies sharpness. -/
theorem ReverseRankMultiplier.greatest_loss [Fintype X] [Fintype Y] (a b : E)
    {T : Matrix (C × A) (D × B) K} {d : ℕ} (hd : ReverseRankMultiplier T d)
    (M : Matrix (A × X) (B × Y) K) (hin : M.rank = d) (hp : 0 < d)
    (hout : (applyProcess T M).rank = 1) :
    IsGreatest (contextLosses a b T) (dist a b * bits d) := by
  constructor
  · have hm := mem_contextLosses a b T M (hin.symm ▸ hp) (hout.symm ▸ Nat.one_pos)
    simpa only [twoSitePrice, hin, hout, bits_one, mul_zero, sub_zero] using hm
  · rintro _ ⟨X, Y, hX, hY, N, _, _, rfl⟩
    exact price_sub_le_of_rank_le a b _ _ _ (hd _ _ N)

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
/-- For a bijection the reverse coefficient array is deterministic too. -/
theorem reverseProcess_deterministic (f : A → B → C) (g : A → B → D)
    (hf : Function.Bijective (jointOutput f g)) [DecidableEq A] [DecidableEq B] :
    let e := Equiv.ofBijective _ hf
    reverseProcess (deterministicProcess K f g) =
      deterministicProcess K (fun c d => (e.symm (c,d)).1) (fun c d => (e.symm (c,d)).2) := by
  intro e
  ext ⟨i,c⟩ ⟨j,d⟩
  have he : (c = f i j ∧ d = g i j) ↔
      (i = (e.symm (c,d)).1 ∧ j = (e.symm (c,d)).2) := by
    rw [← Prod.mk.injEq, ← Prod.mk.injEq, Prod.mk.eta]
    exact eq_comm.trans (e.eq_symm_apply (x := (c,d)) (y := (i,j))).symm
  simp [reverseProcess, deterministicProcess, he]

/-- Feed the inverse process a pair of local reference registers. -/
theorem bijective_reverse_witness [Nonempty A] [Nonempty B] (f : A → B → C)
    (g : A → B → D) (hf : Function.Bijective (jointOutput f g)) :
    ∃ M : Matrix (A × C) (B × D) K, M.rank = (deterministicProcess K f g).rank ∧
      (applyProcess (deterministicProcess K f g) M).rank = 1 := by
  classical
  let e := Equiv.ofBijective _ hf
  let p := fun c d => (e.symm (c,d)).1
  let q := fun c d => (e.symm (c,d)).2
  have hi : Function.Injective (jointOutput p q) := e.symm.injective
  have hT : reverseProcess (deterministicProcess K f g) = deterministicProcess K p q :=
    reverseProcess_deterministic f g hf
  have hR : reverseProcess (deterministicProcess K p q) = deterministicProcess K f g := by
    rw [← hT]
    rfl
  obtain ⟨x⟩ := ‹Nonempty A›
  obtain ⟨y⟩ := ‹Nonempty B›
  have : Nonempty C := ⟨f x y⟩
  have : Nonempty D := ⟨g x y⟩
  refine ⟨applyProcess (deterministicProcess K p q) (localReference K C D), ?_, ?_⟩
  · rw [applyProcess_reference, ← hT, rank_reverseProcess]
  · rw [← hR, applyProcess_deterministic_recover p q hi, rank_localReference]

/-- Every bijection has equal optimal forward and reverse multipliers. -/
theorem bijective_reverse_multiplier_iff [Nonempty A] [Nonempty B] (f : A → B → C)
    (g : A → B → D) (hf : Function.Bijective (jointOutput f g)) (d : ℕ) :
    ReverseRankMultiplier (deterministicProcess K f g) d ↔
      (deterministicProcess K f g).rank ≤ d := by
  constructor
  · intro hd
    obtain ⟨M, hin, hout⟩ := bijective_reverse_witness (K := K) f g hf
    have hm := hd.bound M
    rwa [hin, hout, Nat.mul_one] at hm
  · intro hl X Y _ _ M
    exact (deterministic_reverse_rank_le f g hf.1 M).trans (Nat.mul_le_mul_right _ hl)

/-- For a deterministic bijection the two opposite extremal price
changes have equal magnitude. -/
theorem bijective_greatest_loss [Nonempty A] [Nonempty B] (a b : E) (f : A → B → C)
    (g : A → B → D) (hf : Function.Bijective (jointOutput f g)) :
    IsGreatest (contextLosses a b (deterministicProcess K f g))
      (twoSitePrice a b (deterministicProcess K f g)) := by
  obtain ⟨M, hin, hout⟩ := bijective_reverse_witness (K := K) f g hf
  have hm := (bijective_reverse_multiplier_iff (K := K) f g hf _).mpr le_rfl
  exact hm.greatest_loss a b M hin (deterministic_rank_pos f g) hout

variable [Fintype H] [DecidableEq H]

omit [Fintype C] [Fintype H] in
theorem sendLabel_unmark (f : A → C) (h : A → H) (M : Matrix (A × X) (Unit × Y) K) :
    sendLabel f h (M.submatrix (Equiv.refl _) (Equiv.uniqueProd Y Unit).symm) =
      applyProcess (oneWayProcess K f h) M := by
  have he : (M.submatrix (Equiv.refl _) (Equiv.uniqueProd Y Unit).symm).submatrix id
      (Prod.snd : Unit × Y → Y) = M := by
    ext i ⟨_,y⟩
    rfl
  rw [sendLabel, he]

/-- The sharp reverse multiplier for a one-way transmission exists exactly
when the retained and transmitted values jointly determine the input. -/
theorem sendLabel_reverse_multiplier_iff [Nonempty A] (f : A → C) (h : A → H) (d : ℕ) :
    ReverseRankMultiplier (oneWayProcess K f h) d ↔
      Function.Injective (fun i => (f i, h i)) ∧ largestFiber f ≤ d := by
  classical
  constructor
  · intro hd
    have hi : Function.Injective (jointOutput (fun i (_ : Unit) => f i)
        (fun i _ => h i)) := hd.injective
    refine ⟨fun i j hij => congrArg Prod.fst
      (hi (show jointOutput (fun i (_ : Unit) => f i) (fun i _ => h i) (i,()) =
        jointOutput (fun i (_ : Unit) => f i) (fun i _ => h i) (j,()) from hij)), ?_⟩
    obtain ⟨c, hn, hc⟩ := exists_largestFiber f
    let M := fiberWitness K f c
    have hm := hd.bound (M.submatrix (Equiv.refl _) (Equiv.uniqueProd _ Unit))
    change (M.submatrix (Equiv.refl _) (Equiv.uniqueProd _ Unit)).rank ≤
      d * (sendLabel f h M).rank at hm
    rw [Matrix.rank_submatrix, rank_fiberWitness, rank_sendLabel_fiberWitness, Nat.mul_one] at hm
    exact hc.trans_le hm
  · rintro ⟨hi,hl⟩ X Y _ _ M
    have hm := sendLabel_reverse_rank_le f h hi
      (M.submatrix (Equiv.refl _) (Equiv.uniqueProd Y Unit).symm)
    rw [Matrix.rank_submatrix, sendLabel_unmark] at hm
    exact hm.trans (Nat.mul_le_mul_right _ hl)

end QGCT.TensorPricing
