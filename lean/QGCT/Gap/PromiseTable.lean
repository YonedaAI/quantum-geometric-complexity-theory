module

public import QGCT.Gap.PromiseMask
public import QGCT.Gap.MaskTransfer

/-!
# A sparse table for the masked disjunction

Leave all mask bits free on the prescribed rows.
The fraction of rows specified is unchanged. Each
completion still pays the full binary increase and
at least three ordinary gates per mask bit.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Xor
open BooleanSemantics
variable {S : Finset (BitString n)} {x : BitString n} {F : Wire (n+7*m+r)}
  {p : Program signature (n+7*m+r) k} {α β : ℝ}
local notation "oneWire" => Cslib.Circuits.single

def chooseRow (S : Finset (BitString n)) (x : BitString n) (y : BitString n) :=
  if y ∈ S then y else x

def maskSet (S : Finset (BitString n)) (r : ℕ) : Finset (BitString (n+r)) :=
  univ.filter (fun s => Xor.suffix n r s ∈ S)

def sparseSet (f : Wire n) (m r : ℕ) := maskSet (testSet f m) r

@[simp] theorem maskSet_mem {x : BitString (n+r)} : x ∈ maskSet S r ↔ Xor.suffix n r x ∈ S := by
  simp [maskSet]

theorem maskSet_card (S : Finset (BitString n)) (r : ℕ) : (maskSet S r).card = 2^r * S.card := by
  induction r with
  | zero => rw [show maskSet S 0 = S by ext s; exact maskSet_mem (S:=S) (r:=0) (x:=s),pow_zero,one_mul]
  | succ r ih =>
    rw [pow_succ',mul_assoc,← ih,
      ← show (univ : Finset Bool).card = 2 by decide,← card_product]
    apply card_bij (fun y _ => (y 0,Fin.tail y))
    · intro y hy
      simpa [Xor.suffix] using hy
    · intro y _ z _ h
      exact (Fin.cons_self_tail y).symm.trans
        ((congrArg (fun t : Bool × BitString (n+r) => Xor.pin t.1 t.2) h).trans (Fin.cons_self_tail z))
    rintro ⟨b,y⟩ hy
    exact ⟨Xor.pin b y,by simpa [Xor.suffix,Xor.pin] using hy,by simp [Xor.pin]⟩

theorem sparseSet_fraction (f : Wire n) (m r : ℕ) :
    64^m * (sparseSet f m r).card ≤ (4*m+1)*13^m * 2^(n+7*m+r) := by
  rw [sparseSet,maskSet_card,pow_add]
  calc
    _ = 64^m * (testSet f m).card * 2^r := by ring
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (test_fraction _ _)

theorem rows_in (hx : x ∈ S) (r : ℕ) (y : BitString (n+r)) :
    rows (chooseRow S x) r y ∈ maskSet S r := by
  rw [maskSet_mem]
  induction r with
  | zero =>
    change chooseRow S x y ∈ S
    unfold chooseRow
    split <;> assumption
  | succ r ih =>
    rw [Xor.suffix,rows,liftRows,Xor.pin,Fin.tail_cons]
    exact ih _

theorem include_test (f : Wire n) (m : ℕ) (x : BitString n) :
    includeOld n m x ∈ testSet f m := by
  have hh : activity f m (includeOld n m x) = (f x).toNat := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [activity,includeOld,left_install,right_install,ih,
        show seven (ground 7) = false from seven_zero]
      simp
  exact mem_filter.mpr ⟨mem_univ _,by rw [hh]; exact Bool.toNat_le _⟩

theorem test_live (hf : ¬Static f) (m : ℕ) (a) :
    ¬ Flat (chooseRow (testSet f m) a) (chain f m) := by
  intro h
  refine hf ⟨chain f m (chooseRow (testSet f m) a (ground _)),?_⟩
  funext x
  simpa [chooseRow,include_test,chain_include] using h (includeOld n m x)

theorem sparse_recover (hf : ¬ Static f) (hF : ∀ x ∈ sparseSet f m r, F x = hard f m r x)
    (hp : F ∈ available interpretation p) :
    ∃ j, ∃ Q : Program signature n j, f ∈ available interpretation Q ∧
      j + 11*m + 3*r ≤ k ∧ Q.cost bcost + 11*m + 3*r ≤ p.cost bcost ∧
      Q.cost bcost + Q.cost notCost + 11*m + 3*r ≤ p.cost bcost + p.cost notCost ∧
      Q.cost notCost ≤ p.cost notCost + 1 := by
  let a := includeOld n m (ground n)
  let ρ := chooseRow (testSet f m) a
  have hh : Has (rows ρ r) p (maskParity (chain f m) r) :=
    ⟨F,hp,fun y => hF _ (rows_in (include_test f m (ground n)) r y)⟩
  obtain ⟨i,t,⟨v,hv,he⟩,_,hi,hb,hc,hn⟩ := masked_recover (test_live hf m a) hh
  have hu : Passes (expand (full f) m) v := by
    apply test_iff.mpr
    intro x hx
    simpa [ρ,chooseRow,hx] using he x
  obtain ⟨j,Q,hQ,hj,hb',hn'⟩ := completion_recover hf hu hv
  exact ⟨j,Q,hQ,by omega,by omega,by omega,by omega⟩

theorem sparse_pool (hf : ¬ Static f) (hF : ∀ x ∈ sparseSet f m r, F x = hard f m r x) :
    poolCost {f} + 11*m + 3*r ≤ poolCost {F} := by
  obtain ⟨p,hp⟩ := poolCost_spec ({F} : Pool (n+7*m+r))
  obtain ⟨j,Q,hQ,hj,_⟩ := sparse_recover hf hF (hp (Set.mem_singleton _))
  exact (Nat.add_le_add_right (Nat.add_le_add_right (poolCost_le Q
    (Set.singleton_subset_iff.mpr hQ)) _) _).trans hj

theorem sparse_binary (hf : ¬ Static f) (hF : ∀ x ∈ sparseSet f m r, F x = hard f m r x) :
    binarySize (hard f m r) ≤ binarySize F := by
  obtain ⟨k,p,hp,hb⟩ := optimum F
  obtain ⟨j,Q,hQ,_,hc,_⟩ := sparse_recover hf hF hp
  have hh := binary_le hQ
  rw [(hard_cost hf m r).2.2]
  omega

end QGCT.Gap.PairTests.Isolation.Promise
