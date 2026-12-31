module

public import QGCT.Gap.TourExact
public import QGCT.Gap.LocalSquare
public import QGCT.Gap.SupportTrim

/-!
# The two-input antitone functions

Allow either NAND or NOR and permit both arguments to be
the same input. Together with the constants these give all
antitone functions with at most two essential inputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Tournament.Decreasing

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g : BooleanFunction n} {i j : Fin n}

open Slices.Support
variable {a : Bool} {I : Finset (Fin n)}

def atom (a : Bool) (i j : Fin n) : BooleanFunction n :=
  fun x => if a then !(x i && x j) else !(x i || x j)

def Form (f : BooleanFunction n) :=
  (∃ a, f = fun _ => a) ∨ ∃ a i j, f = atom a i j

theorem atom_swap (a : Bool) (i j : Fin n) : atom a i j = atom a j i := by
  funext x; simp [atom,Bool.and_comm,Bool.or_comm]

theorem atom_self (a : Bool) (i : Fin n) : atom a i i = negwire i := by
  funext x; simp [atom,negwire]

theorem uses_atom (a : Bool) (i j : Fin n) : Uses (atom a i j) i := by
  refine ⟨fun _ => a,?_⟩
  by_cases he : j = i
  · subst j; simp [atom_self,negwire]
  cases a <;> simp [atom,he]

theorem support_atom (a : Bool) (i j : Fin n) : support (atom a i j) = {i,j} := by
  ext k
  rw [mem_support,mem_insert,mem_singleton]
  constructor
  · rintro ⟨x,hx⟩
    by_contra! hn
    exact hx (by simp [atom,Ne.symm hn.1,Ne.symm hn.2])
  rintro (rfl|rfl)
  · exact uses_atom _ _ _
  rw [atom_swap]
  exact uses_atom _ _ _

theorem support_neg (i : Fin n) : support (negwire i) = {i} := by
  rw [← atom_self true,support_atom]; simp

theorem support_const (a : Bool) : support (n:=n) (fun _ => a) = ∅ := by
  ext i
  simp [Uses]

theorem Form.input (hf : Form f) (hi : i ∈ support f) : ∃ a j, f = atom a i j := by
  rcases hf with ⟨a,rfl⟩ | ⟨a,j,k,rfl⟩
  · simp [support_const] at hi
  rw [support_atom,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨_,_,rfl⟩
  exact ⟨a,j,atom_swap _ _ _⟩

theorem form_pair (hs : support f ⊆ {i,j}) (h₀ : f (fun _ => false) = true)
    (h₁ : f (fun _ => true) = false) : Form f := by
  let point (k : Fin n) : BitString n := fun v => decide (v = k)
  have hf (x : BitString n) : f x = if x i then
      (if x j then false else f (point i)) else (if x j then f (point j) else true) := by
    cases hi : x i <;> cases hj : x j
    · apply Eq.trans _ h₀
      apply agree
      intro k hk
      rcases mem_insert.mp (hs (mem_support.mpr hk)) with rfl|hk
      · exact hi
      exact mem_singleton.mp hk ▸ hj
    · have hn : i ≠ j := fun h => by rw [h,hj] at hi; contradiction
      change f x = f (point j)
      apply agree
      intro k hk
      rcases mem_insert.mp (hs (mem_support.mpr hk)) with rfl|hk
      · simp [point,hi,hn]
      rw [mem_singleton.mp hk]; simp [point,hj]
    · have hn : j ≠ i := fun h => by rw [h,hi] at hj; contradiction
      change f x = f (point i)
      apply agree
      intro k hk
      rcases mem_insert.mp (hs (mem_support.mpr hk)) with rfl|hk
      · simp [point,hi]
      rw [mem_singleton.mp hk]; simp [point,hj,hn]
    apply Eq.trans _ h₁
    apply agree
    intro k hk
    rcases mem_insert.mp (hs (mem_support.mpr hk)) with rfl|hk
    · exact hi
    exact mem_singleton.mp hk ▸ hj
  right
  cases hi : f (point i) <;> cases hj : f (point j)
  · exact ⟨false,i,j,by funext x; rw [hf,atom]; cases x i <;> cases x j <;> simp [hi,hj]⟩
  · exact ⟨false,i,i,by funext x; rw [hf]; simp [atom,hi,hj]⟩
  · exact ⟨false,j,j,by funext x; rw [hf]; simp [atom,hi,hj]⟩
  exact ⟨true,i,j,by funext x; rw [hf,atom]; cases x i <;> cases x j <;> simp [hi,hj]⟩

theorem form (ha : Antitone f) (hs : (support f).card ≤ 2) : Form f := by
  rcases (support f).eq_empty_or_nonempty with he|he
  · left
    refine ⟨f (fun _ => false),?_⟩
    funext x
    exact agree fun i hi => (notMem_empty i (he ▸ mem_support.mpr hi)).elim
  obtain ⟨i,_,j,_,ht⟩ := Slices.LocalCoverage.support_pair hs he
  cases h₀ : f (fun _ => false) with
  | false =>
    left
    refine ⟨false,?_⟩
    funext x
    exact le_bot_iff.mp ((ha (show (fun _ => false) ≤ x from bot_le)).trans_eq h₀)
  | true =>
    cases h₁ : f (fun _ => true) with
    | true =>
      left
      refine ⟨true,?_⟩
      funext x
      exact top_le_iff.mp (h₁.ge.trans (ha (show x ≤ (fun _ => true) from le_top)))
    | false => exact form_pair ht h₀ h₁

end QGCT.Gap.Library.Tournament.Decreasing
