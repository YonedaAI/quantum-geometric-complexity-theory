module

public import QGCT.Gap.MarkovPrice

/-!
# Characterizing all submodular prices that charge only NOT

On the input cube the pointwise closure under AND, OR and constants
consists of the functions monotone for the preorder induced by the
generators. This gives two-row invariance directly from the gate
inequalities. No separate profile hypothesis is needed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open QGCT.Voting

variable {n m b : ℕ} {S T : Pool n} {p : SubmodPrice n b}
  {f g : BooleanFunction n}

def NotOnly (p : SubmodPrice n b) : Prop :=
  ∀ S o (v : Fin (signature.Arity o) → BooleanFunction n), (∀ i, v i ∈ S) →
    p.value (insert (applyGate o v) S) ≤ p.value S + notCost o * b

def freeWires (p : SubmodPrice n b) (S : Pool n) : Pool n :=
  {f | p.value (insert f S) ≤ p.value S}

theorem already_free (p : SubmodPrice n b) (S : Pool n) : S ⊆ freeWires p S := by
  intro f hf
  change p.value (insert f S) ≤ p.value S
  rw [Set.insert_eq_of_mem hf]

theorem freeWires_mono (p : SubmodPrice n b) : Monotone (freeWires p) := by
  intro S T hs f hf
  change p.value (insert f S) ≤ p.value S at hf
  change p.value (insert f T) ≤ p.value T
  have hu := p.submod (insert f S) T
  rw [Set.insert_union,Set.union_eq_self_of_subset_left hs] at hu
  have hi := p.mono (Set.subset_inter (Set.subset_insert f S) hs)
  omega

theorem freeWires_zero (h : T ⊆ freeWires p S) : p.value (T ∪ S) = p.value S := by
  have hh (U : Finset (BooleanFunction n)) (hu : (U : Pool n) ⊆ freeWires p S) :
      p.value ((U : Pool n) ∪ S) ≤ p.value S := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert f U _ ih =>
      have hf := freeWires_mono p (Set.subset_union_right (s := (U : Pool n)))
        (hu (mem_insert_self f U))
      rw [coe_insert,Set.insert_union]
      exact le_trans hf (ih fun _ hg => hu (mem_insert_of_mem hg))
  refine le_antisymm ?_ (p.mono Set.subset_union_right)
  simpa only [Set.coe_toFinset] using hh T.toFinset (by simpa using h)

structure Closed (S : Pool n) : Prop where
  constants : HasConstants S
  meet : ∀ f ∈ S, ∀ g ∈ S, meetBit f g ∈ S
  join : ∀ f ∈ S, ∀ g ∈ S, joinBit f g ∈ S

theorem NotOnly.closed (h : NotOnly p) (S : Pool n) : Closed (freeWires p S) := by
  have hg (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
      (ho : notCost o = 0) (hv : ∀ i, v i ∈ freeWires p S) :
      applyGate o v ∈ freeWires p S := by
    have hu := h (Set.range v ∪ S) o v (fun i => Or.inl ⟨i,rfl⟩)
    have ht : Set.range v ⊆ freeWires p S := by rintro _ ⟨i,rfl⟩; exact hv i
    rw [ho,zero_mul,add_zero,freeWires_zero ht] at hu
    exact (p.mono (Set.insert_subset_insert Set.subset_union_right)).trans hu
  have ht (f g : BooleanFunction n) (hf : f ∈ freeWires p S) (hg : g ∈ freeWires p S) :
      ∀ i : Fin 2, (if i.val = 0 then f else g) ∈ freeWires p S :=
    fun i => by split <;> assumption
  exact ⟨fun v => hg (.const v) (fun i => Fin.elim0 i) rfl (fun i => Fin.elim0 i),
    fun f hf g he => hg .and _ rfl (ht f g hf he),
    fun f hf g he => hg .or _ rfl (ht f g hf he)⟩

variable {I : Type*}

theorem Closed.all (h : Closed S) (U : Finset I) (v : I → BooleanFunction n)
    (hv : ∀ i ∈ U, v i ∈ S) : (fun x => decide (∀ i ∈ U, v i x = true)) ∈ S := by
  induction U using Finset.induction_on with
  | empty => simpa using h.constants true
  | @insert i U hi ih =>
    have hh := h.meet _ (hv i (mem_insert_self i U)) _ (ih fun j hj => hv j (mem_insert_of_mem hj))
    refine Eq.mp (congrArg (· ∈ S) (funext fun x => Bool.eq_iff_iff.mpr ?_)) hh
    simp [meetBit]

theorem Closed.any (h : Closed S) (U : Finset I) (v : I → BooleanFunction n)
    (hv : ∀ i ∈ U, v i ∈ S) : (fun x => decide (∃ i ∈ U, v i x = true)) ∈ S := by
  induction U using Finset.induction_on with
  | empty => simpa using h.constants false
  | @insert i U hi ih =>
    have hh := h.join _ (hv i (mem_insert_self i U)) _ (ih fun j hj => hv j (mem_insert_of_mem hj))
    refine Eq.mp (congrArg (· ∈ S) (funext fun x => Bool.eq_iff_iff.mpr ?_)) hh
    simp [joinBit]

theorem Closed.dnf (h : Closed T) (hs : S ⊆ T)
    (hf : ∀ x y, precedes S x y → f x = true → f y = true) : f ∈ T := by
  let v := fun x y => decide (precedes S x y)
  have hv (x) : v x ∈ T := by
    have hu := h.all (S.toFinset.filter fun g => g x = true) id
      (fun g hg => hs (Set.mem_toFinset.mp (mem_filter.mp hg).1))
    apply Eq.mp _ hu
    apply congrArg (· ∈ T)
    funext y
    apply Bool.eq_iff_iff.mpr
    simp only [v,decide_eq_true_eq]
    simp [precedes]
  have hu := h.any (univ.filter fun x => f x = true) v (fun x _ => hv x)
  apply Eq.mp _ hu
  apply congrArg (· ∈ T)
  funext y
  apply Bool.eq_iff_iff.mpr
  simp only [v,decide_eq_true_eq,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨x,hx,hxy⟩ => hf _ _ hxy hx,fun hy => ⟨y,hy,fun _ _ => id⟩⟩

theorem NotOnly.inversion (h : NotOnly p) : InversionPrice p := by
  have hh (S : Pool n) : p.value (hull 2 S) = p.value S := by
    have ht : hull 2 S ⊆ freeWires p S := fun f hf =>
      (h.closed S).dnf (already_free p S) fun _ _ hxy => hxy.hull _ hf
    simpa only [Set.union_eq_self_of_subset_right (hull_extensive 2 S)] using freeWires_zero ht
  constructor
  · intro S T hs
    rw [← hh S,profile_eq_iff.mp hs,hh]
  have ht : monotonePool n ⊆ freeWires p (inputs n) := by
    intro f hf
    change Monotone f at hf
    exact (h.closed _).dnf (already_free p _) fun _ _ hxy =>
      Bool.le_iff_imp.mp (hf (hxy.le Set.Subset.rfl))
  exact Nat.eq_zero_of_le_zero ((p.mono Set.subset_union_left).trans
    ((freeWires_zero ht).trans p.free).le)

theorem InversionPrice.notOnly (h : InversionPrice p) : NotOnly p := by
  intro S o v hv
  have hm := p.submod S (monotonePool n)
  rw [h.2,add_zero] at hm
  let T := S ∪ monotonePool n
  have ht : p.value T ≤ p.value S := (Nat.le_add_right _ _).trans hm
  have hc : HasConstants T := fun _ => Or.inr (show Monotone (fun _ => _) from
    fun _ _ _ => le_rfl)
  have hp (f : BooleanFunction n)
      (hf : ∀ x y, precedes T x y → f x = true → f y = true) :
      p.value (insert f S) ≤ p.value S := by
    have hl : insert f S ⊆ hull 2 T := Set.insert_subset ((hull_two hc).mpr hf)
      (Set.subset_union_left.trans (hull_extensive _ T))
    exact (p.mono hl).trans ((h.1.hull_eq T).le.trans ht)
  cases o with
  | not => simpa using p.step S .not v hv
  | const a => simpa using! hp (fun _ => a) (fun _ _ _ => id)
  | and =>
    rw [notCost_and,zero_mul,add_zero]
    apply hp
    intro x y he
    change (v 0 x && v 1 x) = true → (v 0 y && v 1 y) = true
    simp only [Bool.and_eq_true]
    exact And.imp (he _ (Or.inl (hv 0))) (he _ (Or.inl (hv 1)))
  | or =>
    rw [notCost_or,zero_mul,add_zero]
    apply hp
    intro x y he
    change (v 0 x || v 1 x) = true → (v 0 y || v 1 y) = true
    simp only [Bool.or_eq_true]
    exact Or.imp (he _ (Or.inl (hv 0))) (he _ (Or.inl (hv 1)))

theorem notOnly_iff : NotOnly p ↔ InversionPrice p :=
  ⟨NotOnly.inversion,InversionPrice.notOnly⟩

theorem markov_iff_notOnly (F : BitString n → BitString m) (k : ℕ) :
    (∃ c : Circuit signature n m, c.Computes interpretation F ∧ c.program.cost notCost ≤ k) ↔
      ∀ b : ℕ, ∀ q : SubmodPrice n b, NotOnly q → q.value (coordinates F) ≤ k*b := by
  simp only [notOnly_iff,markov_iff_submodular]

end QGCT.Gap.Slices
