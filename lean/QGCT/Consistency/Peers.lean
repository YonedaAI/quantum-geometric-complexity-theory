module

public import QGCT.Consistency.DensePairs

/-!
# Free column selection and unrestricted output decoding

One test is the raw clause-deletion test on the parent and its
two unit-clause children. Off the diagonal, a matching output
commits the chosen rule to the same rejection as at the diagonal.
Calibration turns each mistaken answer into a true two-child
failure, and arbitrary shorter answers still force a raw failure.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Messages

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}


variable {I : Type*} {A : I → Word → Word} {E : Finset Word} {i l : Name d}
    {f : Word → Bool} {V : Finset (Name d)}

def Reads (A : I → Word → Word) (E : Finset Word) (p : ℕ) (l : Name d) (f : Word → Bool) :=
  f (entry top p l l) = false → ∃ a, ∀ i, entry top p i l ∉ E →
    A a (entry top p i l) = A a (entry top p l l) → f (entry top p i l) = false

theorem select {a : I} {D : Word → Bool} (hl : entry top p l l ∉ E)
    (h : ∀ i, entry top p i l ∉ E → f (entry top p i l) = D (A a (entry top p i l))) :
    Reads A E p l f :=
  fun hn => ⟨a,fun i hi he => (h i hi).trans ((congrArg D he).trans ((h l hl).symm.trans hn))⟩

theorem all {D : I → Word → Bool} (hl : entry top p l l ∉ E)
    (h : ∀ i, entry top p i l ∉ E →
      (f (entry top p i l) = true ↔ ∀ a, D a (A a (entry top p i l)) = true)) :
    Reads A E p l f := by
  intro hn
  obtain ⟨a,ha⟩ := not_forall.mp (fun he => Bool.false_ne_true
    (hn.symm.trans ((h l hl).mpr he)))
  refine ⟨a,fun i hi he => Bool.eq_false_iff.mpr ?_⟩
  exact fun hh => ha ((congrArg (D a) he).symm.trans ((h i hi).mp hh a))

def Safe (E : Finset Word) (p : ℕ) (l : Name d) :=
  ∀ i : Name d, ∀ x ∈ block p i l, x ∉ E

def Plentiful (A : I → Word → Word) (E : Finset Word) (p q : ℕ) (l : Name d) :=
  Safe E p l ∧ ∀ a, q ≤ (peers (A a) top p univ l).card

def Flaws (f : Word → Bool) (E : Finset Word) (p q : ℕ) (l : Name d) :=
  Failing f E p l l ∨ ∃ U : Finset (Name d), q ≤ U.card ∧
    ∀ i ∈ U, i ≠ l ∧ f (entry top p i l) = false ∧ Failing f E p i l

theorem Safe.failing (hs : Safe E p l) (hd : 2 ≤ d)
    (hn : ¬ (f (entry top p i l) = true ↔ i ≠ l)) : Failing f E p i l := by
  have hh := (audit_iff f p hd i l).mpr hn
  exact ⟨hs i,hh,raw f hh⟩

theorem Plentiful.flaws (hs : Plentiful A E p q l) (hd : 2 ≤ d)
    (hr : Reads A E p l f) : Flaws f E p q l := by
  cases hh : f (entry top p l l) with
  | true => exact Or.inl (Safe.failing hs.1 hd (fun h => (h.mp hh) rfl))
  | false =>
    obtain ⟨a,ha⟩ := hr hh
    refine Or.inr ⟨_,hs.2 a,?_⟩
    intro i hi
    obtain ⟨hne,ht⟩ := (mem_filter.mp hi).2
    have hn := ha i (hs.1 i _ (by simp [block])) ht.1
    exact ⟨hne,hn,Safe.failing hs.1 hd (fun h => Bool.false_ne_true (hn.symm.trans (h.mpr hne)))⟩

theorem Flaws.one (h : Flaws f E p q l) (hq : 0 < q) : ∃ i, Failing f E p i l := by
  rcases h with h|⟨U,hu,hh⟩
  · exact ⟨_,h⟩
  obtain ⟨i,hi⟩ := card_pos.mp (hq.trans_le hu)
  exact ⟨i,(hh _ hi).2.2⟩

end QGCT.Consistency.Messages
