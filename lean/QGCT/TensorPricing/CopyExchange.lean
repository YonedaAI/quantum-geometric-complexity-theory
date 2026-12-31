module

public import QGCT.TensorPricing.CopyReverse

/-!
# Sharp reverse cost of simultaneous sends

Both sites send a function of their own label and retain another function
of it. A bounded reverse cost requires that each label be recoverable from
its retained and sent values. In this case the exact reverse multiplier is
the product of the two largest retained fibers. The forward multiplier in
`exchange_rank` instead counts distinct transmitted values.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.TensorPricing

variable {K A B C D H J X Y : Type*} [Field K] [Fintype A] [Fintype B]
    [DecidableEq C] [DecidableEq D] [DecidableEq H] [DecidableEq J]

/-- Swap the two leading labels, leaving the auxiliary coordinate alone. -/
def swapFront (A J X : Type*) : A × J × X ≃ J × A × X :=
  (Equiv.prodAssoc A J X).symm.trans
    (((Equiv.prodComm A J).prodCongr (Equiv.refl X)).trans (Equiv.prodAssoc J A X))

/-- Bob sends first. The newly arrived register is auxiliary for Alice. -/
def bobSends (k : B → J) (g : B → D) (M : Matrix (A × X) (B × Y) K) :
    Matrix (A × J × X) (D × Y) K :=
  (sendLabel g k Mᵀ)ᵀ.submatrix (swapFront _ _ _) (Equiv.refl _)

/-- The simultaneous transformation factors into sequential sends up to
the two harmless changes of parentheses. -/
theorem exchange_sequential (f : A → C) (h : A → H) (k : B → J) (g : B → D)
    (M : Matrix (A × X) (B × Y) K) :
    applyProcess (exchangeProcess K f h k g) M =
      (sendLabel f h (bobSends k g M)).submatrix (Equiv.prodAssoc C J X)
        (Equiv.prodAssoc H D Y) := by
  ext ⟨⟨c,j⟩,x⟩ ⟨⟨u,d⟩,y⟩
  change (∑ z : A × B, exchangeProcess K f h k g ((c,j),z.1) ((u,d),z.2) *
    M (z.1,x) (z.2,y)) = sendLabel f h (bobSends k g M) (c,j,x) (u,d,y)
  rw [Fintype.sum_prod_type, sendLabel_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : c = f i ∧ u = h i
  · rw [ite_eq_left hi]
    change _ = sendLabel g k Mᵀ (d,y) (j,i,x)
    rw [sendLabel_apply]
    refine sum_congr rfl fun l _ => ?_
    simp [exchangeProcess, deterministicProcess, hi.1, hi.2, and_comm, ite_mul]
  · rw [ite_eq_right hi]
    refine sum_eq_zero fun l _ => ?_
    have hn : ¬ ((c,j) = (f i, k l) ∧ (u,d) = (h i, g l)) :=
      fun hp => hi ⟨congrArg Prod.fst hp.1, congrArg Prod.fst hp.2⟩
    simp only [exchangeProcess, deterministicProcess, Matrix.of_apply, ite_eq_right hn, zero_mul]

variable [Fintype C] [Fintype D] [Fintype H] [Fintype J]

/-- Each retained fiber size multiplies the reverse bound once. -/
theorem exchange_reverse_rank_le [Fintype X] [Fintype Y]
    (f : A → C) (h : A → H) (k : B → J) (g : B → D)
    (ha : Function.Injective (fun i => (f i,h i))) (hb : Function.Injective (fun i => (g i,k i)))
    (M : Matrix (A × X) (B × Y) K) :
    M.rank ≤ largestFiber f * largestFiber g *
      (applyProcess (exchangeProcess K f h k g) M).rank := by
  rw [exchange_sequential, Matrix.rank_submatrix, Nat.mul_comm (largestFiber f), Nat.mul_assoc]
  have hr : M.rank ≤ largestFiber g * (bobSends k g M).rank := by
    rw [bobSends, Matrix.rank_submatrix, Matrix.rank_transpose, ← Matrix.rank_transpose M]
    exact sendLabel_reverse_rank_le g k hb Mᵀ
  exact hr.trans (Nat.mul_le_mul_left _ (sendLabel_reverse_rank_le f h ha _))

/-- At fixed retained labels, each auxiliary register records the other
site's full input. -/
def exchangeFiberWitness (K : Type*) [Field K] [DecidableEq A] [DecidableEq B]
    (f : A → C) (g : B → D) (c : C) (d : D) :
    Matrix (A × {i // g i = d}) (B × {i // f i = c}) K :=
  Matrix.of fun i j => if (i.1, j.1) = (j.2.val, i.2.val) then 1 else 0

omit [Fintype C] [Fintype D] in
theorem rank_exchangeFiberWitness_ge [DecidableEq A] [DecidableEq B]
    (f : A → C) (g : B → D) (c : C) (d : D) :
    Fintype.card {i // f i = c} * Fintype.card {i // g i = d} ≤
      (exchangeFiberWitness K f g c d).rank := by
  let Z := {i // f i = c} × {i // g i = d}
  let l := fun z : Z => (z.1.val,z.2)
  let r := fun z : Z => (z.2.val,z.1)
  have he : (exchangeFiberWitness K f g c d).submatrix l r = 1 := by
    ext i j
    have hij : (i.1.val,j.2.val) = (j.1.val,i.2.val) ↔ i = j :=
      ⟨fun h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h).symm), fun h => h ▸ rfl⟩
    simp only [Matrix.submatrix_apply, exchangeFiberWitness, Matrix.of_apply, l, r,
      hij, Matrix.one_apply]
  have hm := (exchangeFiberWitness K f g c d).rank_submatrix_le_of_finite_width l r
  rwa [he, Matrix.rank_one, Fintype.card_prod] at hm

omit [Fintype C] [Fintype D] [Fintype H] [Fintype J] in
theorem applyProcess_exchangeFiberWitness [DecidableEq A] [DecidableEq B]
    (f : A → C) (h : A → H) (k : B → J) (g : B → D) (c : C) (d : D) :
    applyProcess (exchangeProcess K f h k g) (exchangeFiberWitness K f g c d) =
      vecMulVec (fun i => if i.1 = (c, k i.2.val) then 1 else 0)
        (fun j => if j.1 = (h j.2.val,d) then 1 else 0) := by
  ext ⟨l,x⟩ ⟨r,y⟩
  simp only [applyProcess, exchangeFiberWitness, Matrix.of_apply]
  rw [sum_eq_single (y.val,x.val)]
  · simp [exchangeProcess, deterministicProcess, x.property, y.property,
      vecMulVec_apply, and_comm, ← ite_and]
  · intro z _ hz
    simp [hz]
  · simp

omit [Fintype C] [Fintype J] in
@[simp] theorem rank_applyProcess_exchangeFiberWitness [DecidableEq A] [DecidableEq B]
    (f : A → C) (h : A → H) (k : B → J) (g : B → D) (c : C) (d : D)
    [Nonempty {i // f i = c}] [Nonempty {i // g i = d}] :
    (applyProcess (exchangeProcess K f h k g) (exchangeFiberWitness K f g c d)).rank = 1 := by
  obtain ⟨i⟩ := ‹Nonempty {i // f i = c}›
  obtain ⟨j⟩ := ‹Nonempty {i // g i = d}›
  refine le_antisymm ?_ ?_
  · rw [applyProcess_exchangeFiberWitness]
    exact Matrix.rank_vecMulVec_le _ _
  · let l := fun _ : Unit => ((c,k j.val),j)
    let r := fun _ : Unit => ((h i.val,d),i)
    have he : (applyProcess (exchangeProcess K f h k g)
        (exchangeFiberWitness K f g c d)).submatrix l r = 1 := by
      ext x y
      simp [l, r, applyProcess_exchangeFiberWitness, vecMulVec_apply]
    have hm := (applyProcess (exchangeProcess K f h k g)
      (exchangeFiberWitness K f g c d)).rank_submatrix_le_of_finite_width l r
    rwa [he, Matrix.rank_one, Fintype.card_unit] at hm

variable [Nonempty A] [Nonempty B]

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype H] [Fintype J]
    [DecidableEq C] [DecidableEq D] [DecidableEq H] [DecidableEq J] in
theorem exchange_injective_iff (f : A → C) (h : A → H) (k : B → J) (g : B → D) :
    Function.Injective (jointOutput (fun i j => (f i, k j)) (fun i j => (h i, g j))) ↔
      Function.Injective (fun i => (f i,h i)) ∧ Function.Injective (fun j => (g j,k j)) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  constructor
  · intro hi
    constructor
    · intro i j he
      have hj := hi (a₁ := (i,b)) (a₂ := (j,b))
        (by simp [jointOutput, (Prod.mk.inj he).1, (Prod.mk.inj he).2])
      exact congrArg Prod.fst hj
    · intro i j he
      have hj := hi (a₁ := (a,i)) (a₂ := (a,j))
        (by simp [jointOutput, (Prod.mk.inj he).1, (Prod.mk.inj he).2])
      exact congrArg Prod.snd hj
  · rintro ⟨ha, hb⟩ ⟨i,j⟩ ⟨i',j'⟩ he
    simp only [jointOutput, Prod.mk.injEq] at he
    exact Prod.ext (ha (Prod.ext he.1.1 he.2.1)) (hb (Prod.ext he.2.2 he.1.2))

/-- The two directions independently contribute their largest retained
fiber. A collision in either direction rules out every finite bound. -/
theorem exchange_reverse_multiplier_iff
    (f : A → C) (h : A → H) (k : B → J) (g : B → D) (m : ℕ) :
    ReverseRankMultiplier (exchangeProcess K f h k g) m ↔
      Function.Injective (fun i => (f i,h i)) ∧ Function.Injective (fun j => (g j,k j)) ∧
        largestFiber f * largestFiber g ≤ m := by
  classical
  constructor
  · intro hm
    obtain ⟨ha,hb⟩ := (exchange_injective_iff f h k g).mp hm.injective
    obtain ⟨c, hc, he⟩ := exists_largestFiber f
    obtain ⟨d, hd, ht⟩ := exists_largestFiber g
    refine ⟨ha, hb, ?_⟩
    have hu := hm.bound (exchangeFiberWitness K f g c d)
    rw [rank_applyProcess_exchangeFiberWitness, Nat.mul_one] at hu
    rw [he, ht]
    exact (rank_exchangeFiberWitness_ge f g c d).trans hu
  · rintro ⟨ha,hb,hl⟩ X Y _ _ M
    exact (exchange_reverse_rank_le f h k g ha hb M).trans (Nat.mul_le_mul_right _ hl)

variable {E : Type*} [PseudoMetricSpace E]

/-- Both directions can attain their maximum loss on the same matrix. -/
theorem exchange_greatest_loss (a b : E)
    (f : A → C) (h : A → H) (k : B → J) (g : B → D)
    (ha : Function.Injective (fun i => (f i,h i))) (hb : Function.Injective (fun i => (g i,k i))) :
    IsGreatest (contextLosses a b (exchangeProcess K f h k g))
      (dist a b * (bits (largestFiber f) + bits (largestFiber g))) := by
  classical
  obtain ⟨c, hc, he⟩ := exists_largestFiber f
  obtain ⟨d, hd, ht⟩ := exists_largestFiber g
  have hp : 0 < largestFiber f := he.symm ▸ Fintype.card_pos
  have hq : 0 < largestFiber g := ht.symm ▸ Fintype.card_pos
  have hm := (exchange_reverse_multiplier_iff (K := K) f h k g _).mpr ⟨ha,hb,le_rfl⟩
  have ho := rank_applyProcess_exchangeFiberWitness (K := K) f h k g c d
  rw [← bits_mul hp hq]
  refine hm.greatest_loss a b (exchangeFiberWitness K f g c d) ?_ (Nat.mul_pos hp hq) ho
  refine le_antisymm ?_ ?_
  · have hr := hm.bound (exchangeFiberWitness K f g c d)
    rwa [ho, Nat.mul_one] at hr
  · rw [he, ht]
    exact rank_exchangeFiberWitness_ge f g c d

/-- At positive distance a finite loss bound exists precisely when each
sender's two outgoing labels jointly identify its input. -/
theorem exchange_bounded_loss_iff (a b : E) (hab : 0 < dist a b)
    (f : A → C) (h : A → H) (k : B → J) (g : B → D) :
    BddAbove (contextLosses a b (exchangeProcess K f h k g)) ↔
      Function.Injective (fun i => (f i,h i)) ∧ Function.Injective (fun j => (g j,k j)) :=
  (deterministic_bounded_loss_iff a b hab _ _).trans (exchange_injective_iff f h k g)

end QGCT.TensorPricing
