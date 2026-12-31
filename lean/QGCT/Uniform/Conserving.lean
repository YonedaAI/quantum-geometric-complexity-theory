module

public import QGCT.Uniform.Fibers
public import QGCT.Uniform.Effective

/-!
# One effective length-preserving involution for a presentation

Exactly two words in each nonzero length sector are moved. The same
involution witnesses every relation in a computable list that splits
arbitrarily fine polynomial-time partitions at infinitely many lengths.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Filter QGCT.Uniform.Search
open scoped Classical

namespace QGCT.Uniform.Level

def Recurrent (r : Edge → Prop) :=
  ∀ k : ℕ, ∃ᶠ n in atTop, ∃ z, twin n k z ∧ r z

def Preserves (e : Pairs) :=
  ∀ (n : ℕ) (b : Bool), (e (n,b)).length = n+1

def Serves (e : Pairs) (R : Request) :=
  ∀ i, Recurrent (fun z => R (i,z)) →
    ∃ᶠ n in atTop, R (i,e (n,false),e (n,true))

theorem Preserves.invariant {e : Pairs} (h : Preserves e) (x : Word) :
    (swap e x).length = x.length := by
  by_cases hx : x ∈ Set.range e
  · obtain ⟨⟨n,b⟩,rfl⟩ := hx
    rw [swap_apply,h,h]
  rw [swap_fixed e hx]

variable {R : Request} {a : ℕ → ℕ}

def valid (R : Request) (a : ℕ → ℕ) (n : ℕ) (z : Edge) :=
  (a n ≤ n ∧ fits R (n,a n) z) ∨ (n < a n ∧ twin n n z)

theorem selected (hR : ComputablePred R) (ha : Computable a)
    (hs : ∀ n, a n ≤ n → available R (n,a n)) :
    ∃ g : ℕ → Edge, Computable g ∧ ∀ n, valid R a n (g n) := by
  apply Search.choice
  · have hl : Computable (fun z : ℕ × Edge => a z.1) := ha.comp Computable.fst
    exact (ForMathlib.ComputablePred.and (ComputablePred.nat_le hl Computable.fst)
      ((fits_effective R hR).comp ((Computable.fst.pair hl).pair Computable.snd))).or
      (ForMathlib.ComputablePred.and (ComputablePred.nat_lt Computable.fst hl)
        (twin_effective.comp ((Computable.fst.pair Computable.fst).pair Computable.snd)))
  intro n
  rcases le_or_gt (a n) n with h|h
  · obtain ⟨z,hz⟩ := hs n h
    exact ⟨z,Or.inl ⟨h,hz⟩⟩
  obtain ⟨z,hz⟩ := twins n
  exact ⟨z,Or.inr ⟨h,hz⟩⟩

variable {g : ℕ → Edge}

theorem valid.twin {n : ℕ} {z : Edge} (h : valid R a n z) : twin n (min (a n) n) z := by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · rw [min_eq_left h]
    exact h'.1
  rw [min_eq_right h.le]
  exact h'

theorem values (h : ∀ n, valid R a n (g n)) (n : ℕ) (b : Bool) :
    (port (g n) b).length = n+1 := by
  cases b
  · exact (h n).twin.1
  exact (h n).twin.2.1

def pairing (h : ∀ n, valid R a n (g n)) : Pairs where
  toFun p := port (g p.1) p.2
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    change port (g i) b = port (g j) c at he
    have hij : i+1 = j+1 := (values h i b).symm.trans
      ((congrArg List.length he).trans (values h j c))
    obtain rfl : i = j := Nat.succ.inj hij
    have hn : (g i).1 ≠ (g i).2 := (h i).twin.2.2.1
    cases b <;> cases c
    · rfl
    · exact False.elim (hn he)
    · exact False.elim (hn he.symm)
    rfl

theorem conservation (hR : ComputablePred R) :
    ∃ S : Quiet, Preserves S.pair ∧ Serves S.pair R := by
  obtain ⟨a,ha,ht,_,hs,hj⟩ := Priority.schedule _ (available_effective R hR)
  obtain ⟨f,hf,h⟩ := selected hR ha hs
  let e := pairing h
  have he : Preserves e := values h
  have hq (A) (hA : A ∈ Complexity.P Encoding.encBits) :
      ∀ᶠ n in atTop, agree e A n := by
    obtain ⟨k,rfl⟩ := exhaustive hA
    filter_upwards [ht.eventually (eventually_gt_atTop k),eventually_gt_atTop k] with n hn hn'
    exact (h n).twin.2.2.2 k (lt_min hn hn')
  have hb (j b) : j < Encodable.encode (e (j,b)) :=
    (show j < (e (j,b)).length by rw [he j b]; omega).trans_le (Encodable.length_le_encode _)
  refine ⟨⟨e,hq,Computable.fst.comp hf,Computable.snd.comp hf,hb⟩,he,?_⟩
  intro i hi
  rw [frequently_atTop]
  intro t
  let j := Nat.pair i t
  have hu : j.unpair.1 = i := by simp [j]
  have hav : ∃ᶠ n in atTop, available R (n,j) := by
    simpa only [available,fits,hu] using hi j
  obtain ⟨n,hjn,han⟩ := hj j hav
  have hle : a n ≤ n := han.symm ▸ hjn
  have hr : R ((a n).unpair.1,f n) := ((h n).resolve_right
    (fun hl => (not_lt.mpr hle) hl.1)).2.2
  rw [han,hu] at hr
  exact ⟨n,(Nat.right_le_pair _ _).trans hjn,hr⟩

end QGCT.Uniform.Level
