module

public import QGCT.Gap.IsolationWeighted

/-!
# Polarity labels paid by actual NOT gates

Identify complementary wires only when their class was the
site of an actual inversion. Otherwise the two raw signs
receive separate binary vertices. A row shift changes only
the orientation of input labels.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.ExactOr

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate
open QGCT.Masking (shift)

structure Book (n : ℕ) where
  raw : Finset (Wire n)
  offset : BitString n
  tokens : Finset (Wire n)
  mixed : Bool

instance : Membership (Wire n) (Book n) := ⟨fun A u => u ∈ A.raw⟩

variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

namespace Book

def twist (A : Book n) (u : Wire n) :=
  if normalize u ∈ A.tokens then u (ground n)
  else decide (∃ i, normalize u = source i ∧ A.offset i = true)

def tag (A : Book n) (u : Wire n) : Wire n := fun s => u s ^^ A.twist u

def signed (A : Book n) : Book n := {A with mixed := true}

def Allows (A : Book n) (b : Bool) := b = false ∨ A.mixed = true

def extra (A : Book n) (x : Wire n) := if x ∈ A.tokens then 1 else 0

def due (A : Book n) (ρ : Slice n r) (x : Wire n) :=
  if A.mixed = true ∧ ρ.Cold x then 0 else A.extra x

def fees (A : Book n) (ρ : Slice n r) (P : Scheme D) := ∑ x ∈ P.all, A.due ρ x

@[simp] theorem normalize_tag (A : Book n) (u : Wire n) :
    normalize (A.tag u) = normalize u := by
  funext s
  simp [normalize,tag]
  cases A.twist u <;> cases u (ground n) <;> rfl

theorem collision (h : A.tag x = A.tag y) (hne : x ≠ y) :
    A.tag x ∈ A.tokens := by
  have he : normalize x = normalize y := by
    rw [← A.normalize_tag x,← A.normalize_tag y,h]
  by_cases ht : normalize x ∈ A.tokens
  · have hm : A.tag x = normalize x := by funext s; simp [tag,twist,ht,normalize]
    exact hm ▸ ht
  have ht' : A.twist x = A.twist y := by rw [twist,twist,← he,ite_eq_right ht,ite_eq_right ht]
  exact (hne (funext fun s => by simpa [tag,ht'] using congrFun h s)).elim

@[simp] theorem tag_primary (A : Book n) (i : Fin n) :
    A.tag (source i ∘ shift A.offset) = source i := by
  have ht : A.twist (source i ∘ shift A.offset) = A.offset i := by
    rw [twist,source_shift]
    split
    · simp [source,shift,ground]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact ⟨fun ⟨j,hj,h⟩ => (injective hj).symm ▸ h, fun h => ⟨i,rfl,h⟩⟩
  funext s
  rw [tag,ht]
  simp [source,shift]

theorem tag_low (A : Book n) (h : x (ground n) = false) (hn : x ∉ base n) :
    A.tag x = x := by
  have hh : ¬∃ i, x = source i ∧ A.offset i = true := by
    rintro ⟨i,hi,_⟩
    exact hn (mem_base.mpr ⟨i,hi.symm⟩)
  funext s
  simp [tag,twist,normalized_eq h,h,hh]

theorem due_le (A : Book n) (ρ : Slice n r) (x : Wire n) : A.due ρ x ≤ A.extra x := by
  unfold due
  split <;> omega

theorem fees_le (A : Book n) (ρ : Slice n r) (P : Scheme D) :
    A.fees ρ P ≤ A.tokens.card := by
  apply (sum_le_sum (s:=P.all) (fun x _ => A.due_le ρ x)).trans
  unfold extra
  rw [← card_filter]
  exact card_le_card (fun _ hx => (mem_filter.mp hx).2)

theorem fees_split (A : Book n) (ρ : Slice n r) (P : Scheme D) :
    A.fees ρ P = (∑ x ∈ base n, A.due ρ x) + ∑ x ∈ P.gates, A.due ρ x :=
  sum_union (disjoint_left.mpr (fun _ hx hg => P.fresh _ hg hx))

end Book

def Physical (A : Book n) (z x y : Wire n) :=
  ∃ F, (F = Bool.and ∨ F = Bool.or) ∧
    ∃ u ∈ A, ∃ v ∈ A, A.tag u = x ∧ A.tag v = y ∧
      entry F u v ∈ A ∧ A.tag (entry F u v) = z

end QGCT.Gap.PairTests.Isolation.ExactOr
