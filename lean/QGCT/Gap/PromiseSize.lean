module

public import QGCT.Gap.PromiseLayers
public import QGCT.Gap.MaskDistance

/-!
# Size of the prescribed table

The exact row count depends on the number of zeros of
the old function. At most (4m+1)(13/64)^m of all rows
are needed, uniformly in the old arity.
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

variable {T : Tests r} {U : Tests n} {p : Program signature n k}

open QGCT.Gap.PairTests.Isolation.Xor (rejected rejected_chain rejected_seven reinstall)

def select (e : Vertex ⊕ Fin r ≃ Fin n) (v : Bool) (S : Finset (BitString r)) :=
  univ.filter (fun x => seven (left e x) = v ∧ right e x ∈ S)

theorem select_card (e : Vertex ⊕ Fin r ≃ Fin n) (v : Bool) (S : Finset (BitString r)) :
    (select e v S).card = (if v then 102 else 26) * S.card := by
  have hh : #{x | seven x = v} = if v then 102 else 26 := by
    cases v
    · exact rejected_seven
    have hr := card_filter_add_card_filter_not (s:=univ) (fun x => seven x = true)
    have hu : (univ : Finset (BitString 7)).card = 128 := by simp [BitString]
    simp only [Bool.not_eq_true] at hr
    change _ + rejected seven = _ at hr
    rw [hu,rejected_seven] at hr
    change _ = 102
    omega
  rw [← hh,← card_product]
  apply card_bij (fun x _ => (left e x,right e x))
  · intro x hx
    simpa [select] using hx
  · intro x _ y _ he
    exact (reinstall e x).symm.trans
      ((congrArg (fun z => install e z.1 z.2) he).trans (reinstall e y))
  rintro ⟨p,a⟩ h
  exact ⟨install e p a,by simpa [select] using h,by simp⟩

theorem test_step (g : Wire r) (m : ℕ) :
    (testSet g (m+1)).card = 26*(testSet g m).card + 102*(26^m * rejected g) := by
  let e := next (r+7*m)
  let Z := univ.filter (fun x => chain g m x = false)
  have hh : testSet g (m+1) = select e false (testSet g m) ∪ select e true Z := by
    ext x
    rw [testSet,mem_filter]
    simp only [testSet,activity,select,Z,mem_union,mem_filter,mem_univ,true_and,chain_iff,e]
    cases seven (left (next (r+7*m)) x) <;> simp
  have hd : Disjoint (select e false (testSet g m)) (select e true Z) := by
    refine disjoint_left.mpr (fun _ ha hb => ?_)
    exact Bool.false_ne_true ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hb).2.1)
  have hz : Z.card = 26^m * rejected g := rejected_chain g m
  rw [hh,card_union_of_disjoint hd,select_card,select_card,hz]
  rfl

theorem test_card (g : Wire r) (m : ℕ) :
    26*(testSet g m).card = 26^m * (26*2^r + 102*m*rejected g) := by
  induction m with
  | zero =>
    have hh : testSet g 0 = univ := by
      ext s
      simp [testSet,activity,Bool.toNat_le]
    rw [hh]
    simp [BitString]
  | succ m ih =>
    rw [test_step,ih,pow_succ]
    ring

theorem test_bound (g : Wire r) (m : ℕ) :
    (testSet g m).card ≤ 26^m * ((4*m+1)*2^r) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 26 by decide)
  rw [test_card]
  have hu := Xor.rejected_le g
  calc
    _ ≤ 26^m * (26*2^r + 104*m*2^r) := by
      gcongr
      decide
    _ = _ := by ring

theorem test_fraction (g : Wire r) (m : ℕ) :
    64^m * (testSet g m).card ≤ (4*m+1)*13^m * 2^(r+7*m) := by
  apply (Nat.mul_le_mul_left _ (test_bound g m)).trans
  rw [pow_add,pow_mul,← mul_assoc,← mul_pow,show 64*26 = 13*2^7 by decide,mul_pow]
  exact le_of_eq (by ring)

end QGCT.Gap.PairTests.Isolation.Promise
