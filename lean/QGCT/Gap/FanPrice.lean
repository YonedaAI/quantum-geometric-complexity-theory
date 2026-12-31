module

public import QGCT.Gap.SevenMinimal

/-!
# A submodular price on disjoint ascending chains

The endpoints of different chains lie below one another's
complements. A monotone self-dual wire can therefore be true on
at most one endpoint. This leaves room for a one-time charge of
m−1 when a pool first acquires a wire outside that class.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fan

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m : ℕ} {S T : Pool n} {f : BooleanFunction n}

structure Path (n : ℕ) where
  a : BitString n
  b : BitString n
  c : BitString n
  d : BitString n
  ab : a ≤ b
  bc : b ≤ c
  cd : c ≤ d

def Path.rows (p : Path n) := [p.a,p.b,p.c,p.d]

theorem Path.chain (p : Path n) : p.rows.IsChain (· ≤ ·) := by
  simp [rows,p.ab,p.bc,p.cd,List.isChain_cons_cons]

def charge (p : Path n) (S : Pool n) := min (drops p.rows S) 2

theorem charge_mono (p : Path n) : Monotone (charge p) :=
  fun _ _ h => min_le_min_right _ (drops_mono _ h)

theorem charge_square (p : Path n) (S T : Pool n) :
    charge p (S ∪ T) + charge p (S ∩ T) ≤ charge p S + charge p T := by
  have hs := drops_mono p.rows (Set.inter_subset_left (s := S) (t := T))
  have ht := drops_mono p.rows (Set.inter_subset_right (s := S) (t := T))
  have hh := drops_square p.rows S T
  unfold charge
  omega

theorem charge_step (p : Path n) (S : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    charge p (insert (applyGate o v) S) ≤ charge p S+1 := by
  have hh := drops_step p.rows S o v hv
  unfold charge
  omega

def initial (S : Pool n) := DualPool S ∧ ∀ f ∈ S, Monotone f

theorem initial_inputs (n : ℕ) : initial (inputs n) := by
  refine ⟨dual_inputs _,?_⟩
  rintro _ ⟨i,rfl⟩ _ _ h
  exact h i

theorem initial_subset (h : S ⊆ T) (ht : initial T) : initial S :=
  ⟨ht.1.subset h,fun _ hf => ht.2 _ (h hf)⟩

theorem initial_hull (S : Pool n) : initial (hull 2 S) ↔ initial S := by
  refine ⟨initial_subset (hull_extensive _ _),fun hs => ⟨hs.1.hull,?_⟩⟩
  intro f hf x y h
  have he : precedes S x y := fun _ hg => Bool.le_iff_imp.mp (hs.2 _ hg h)
  exact Bool.le_iff_imp.mpr (he.hull f hf)

def activation (m : ℕ) (S : Pool n) := if initial S then 0 else m-1

theorem activation_mono (m : ℕ) : Monotone (activation (n := n) m) := by
  intro S T h
  have := initial_subset h
  unfold activation
  split_ifs <;> first | omega | tauto

theorem activation_square (m : ℕ) (S T : Pool n) :
    activation m (S ∪ T) + activation m (S ∩ T) ≤ activation m S + activation m T := by
  have hu (hs : initial S) (ht : initial T) : initial (S ∪ T) :=
    ⟨fun _ h => h.elim (hs.1 _) (ht.1 _),fun _ h => h.elim (hs.2 _) (ht.2 _)⟩
  have hs := initial_subset (Set.inter_subset_left (s := S) (t := T))
  have ht := initial_subset (Set.inter_subset_right (s := S) (t := T))
  unfold activation
  split_ifs <;> first | omega | tauto

theorem first_not (p : Path n) (hf : f ∈ S) (hs : initial S) (hh : f p.d ≠ true) :
    charge p (insert (fun x => !(f x)) S) = 0 := by
  have hl (x) (h : x ≤ p.d) : f x = false :=
    Bool.eq_false_iff.mpr fun he => hh (Bool.le_iff_imp.mp (hs.2 _ hf h) he)
  have he := drops_insert p.rows S (fun x => !(f x))
  rw [drops_free p.chain hs.2] at he
  have hz : chainDecrease (fun x => !(f x)) p.rows = 0 := by
    simp [Path.rows,chainDecrease,hl _ (p.ab.trans (p.bc.trans p.cd)),
      hl _ (p.bc.trans p.cd),hl _ p.cd,hl _ le_rfl]
  rw [hz] at he
  unfold charge
  omega

theorem first_gate (p : Path n) (hs : initial S) (o : Op) (ho : o ≠ .not)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    charge p (insert (applyGate o v) S) = 0 := by
  have hm : Monotone (applyGate o v) := by
    intro x y h
    cases o with
    | not => contradiction
    | const => exact le_rfl
    | and =>
      apply Bool.le_iff_imp.mpr
      change (v 0 x && v 1 x) = true → (v 0 y && v 1 y) = true
      simp only [Bool.and_eq_true]
      exact And.imp (Bool.le_iff_imp.mp (hs.2 _ (hv 0) h)) (Bool.le_iff_imp.mp (hs.2 _ (hv 1) h))
    | or =>
      apply Bool.le_iff_imp.mpr
      change (v 0 x || v 1 x) = true → (v 0 y || v 1 y) = true
      simp only [Bool.or_eq_true]
      exact Or.imp (Bool.le_iff_imp.mp (hs.2 _ (hv 0) h)) (Bool.le_iff_imp.mp (hs.2 _ (hv 1) h))
  rw [charge,drops_free p.chain]
  · rfl
  rintro _ (rfl | h)
  · exact hm
  exact hs.2 _ h

structure Family (n m : ℕ) where
  path : Fin m → Path n
  disjoint : ∀ i j, i ≠ j → (path i).d ≤ mirror (path j).d

namespace Family

variable (F : Family n m)

def mass (S : Pool n) := ∑ i, charge (F.path i) S

theorem sparse (hs : initial S) (hf : f ∈ S) (i j : Fin m) (hne : i ≠ j)
    (hj : f (F.path j).d = true) : f (F.path i).d ≠ true := by
  have hh := hs.2 _ hf (F.disjoint i j hne)
  rw [hs.1 _ hf,hj] at hh
  exact fun h => Bool.false_ne_true (Bool.le_iff_imp.mp hh h)

theorem mass_initial (hs : initial S) : F.mass S = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [charge,drops_free (F.path i).chain hs.2]
  rfl

theorem mass_gate (hs : initial S) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    F.mass (insert (applyGate o v) S) ≤ 1 := by
  by_cases ho : o = .not
  · subst o
    by_cases he : ∃ j, v 0 (F.path j).d = true
    · obtain ⟨j,hj⟩ := he
      rw [mass,Finset.sum_eq_single j]
      · have hh := charge_step (F.path j) S .not v hv
        simpa [charge,drops_free (F.path j).chain hs.2] using hh
      · exact fun i _ hi => first_not _ (hv 0) hs (F.sparse hs (hv 0) i j hi hj)
      simp
    push Not at he
    change F.mass (insert (fun x => !(v 0 x)) S) ≤ 1
    rw [mass,Finset.sum_eq_zero (fun i _ => first_not _ (hv 0) hs (he i))]
    decide
  rw [mass,Finset.sum_eq_zero (fun i _ => first_gate _ hs o ho v hv)]
  decide

def price (hm : 0 < m) : SubmodPrice n m where
  value S := F.mass S + activation m S
  mono _ _ h := Nat.add_le_add (Finset.sum_le_sum (fun _ _ => charge_mono _ h)) (activation_mono _ h)
  free := by simp [F.mass_initial (initial_inputs n),activation,initial_inputs]
  submod S T := by
    rw [add_add_add_comm,add_add_add_comm (F.mass S)]
    refine Nat.add_le_add ?_ (activation_square m S T)
    unfold mass
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => charge_square _ _ _
  step S o v hv := by
    by_cases hs : initial S
    · have hh := F.mass_gate hs o v hv
      unfold activation
      split_ifs <;> omega
    have hh : F.mass (insert (applyGate o v) S) ≤ F.mass S + m := by
      have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => charge_step (F.path i) S o v hv)
      simpa [mass,Finset.sum_add_distrib] using hu
    unfold activation
    split_ifs <;> omega

theorem price_invariant (hm : 0 < m) : ProfileInvariant 2 (F.price hm).value := by
  intro S T h
  have hu (U : Pool n) : (F.price hm).value (hull 2 U) = (F.price hm).value U := by
    simp [price,mass,charge,drops_hull,activation,initial_hull]
  rw [← hu S,profile_eq_iff.mp h,hu]

end Family

end QGCT.Gap.Slices.Fan
