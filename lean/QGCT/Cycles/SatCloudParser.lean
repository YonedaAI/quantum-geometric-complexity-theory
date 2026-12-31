module

public import QGCT.Cycles.SatCloudDifference

/-!
# Exact half-length obstruction from the outer delimiter grammar

A difference of two branches is supported in the union of their
allowed suffixes. When that difference vanishes, the common restriction
is supported in their intersection. Three states suffice to carry out
this induction over all raw words.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


variable {A : Type*} [AddCommGroup A]

def Vanish (A : Type*) [AddCommGroup A] (L : Word → Prop) (n r : ℕ) :=
  ∀ {g : Word → A} {k : ℕ}, Low n k g → k < r →
    (∀ x : Word, x.length = n → g x ≠ 0 → L x) →
    ∀ x : Word, x.length = n → g x = 0

theorem Vanish.trivial (L : Word → Prop) : Vanish A L n 0 :=
  fun _ hk => False.elim (Nat.not_lt_zero _ hk)

theorem Vanish.empty : Vanish A (fun _ => False) n r :=
  fun _ _ h x hx => Classical.byContradiction (h x hx)

theorem Vanish.step {s : ℕ} {L U V : Word → Prop}
    (hU : Vanish A U n s) (hV : Vanish A V n d)
    (hu : ∀ x, L (true::x) ∨ L (false::x) → U x)
    (hv : ∀ x, L (true::x) → L (false::x) → V x)
    (hs : r ≤ s+1) (hd : r ≤ d) : Vanish A L (n+1) r := by
  intro g k hg hk h
  have he (x : Word) (hx : x.length = n) : g (true::x) = g (false::x) := by
    by_cases hz : k = 0
    · subst k
      exact hg.zero_order (by simp [hx]) (by simp [hx])
    apply sub_eq_zero.mp
    apply hU hg.diff (by omega) _ x hx
    intro y hy hy'
    apply hu
    by_cases ht : g (true::y) = 0
    · exact Or.inr (h _ (by simp [hy]) (fun h₀ => hy' (by simp [difference,h₀,ht])))
    exact Or.inl (h _ (by simp [hy]) ht)
  have hz : ∀ x : Word, x.length = n → g (false::x) = 0 := by
    refine hV (hg.restrict false) (by omega) (fun x hx he' => ?_)
    exact hv x (h _ (by simp [hx]) (by rw [he x hx];exact he'))
      (h _ (by simp [hx]) he')
  intro x hx
  cases x with
  | nil => simp at hx
  | cons b y =>
    have hy : y.length = n := Nat.succ.inj hx
    cases b
    · exact hz y hy
    exact (he y hy).trans (hz y hy)

def safe (x : Word) := [] ∉ frames x
def insideFrame (x : Word) := safe (dropDelimited x)

def pending : Word → Prop
  | [] => True
  | _::x => insideFrame x

def eitherState (x : Word) := insideFrame x ∨ pending x
def bothStates (x : Word) := safe x ∧ pending x

theorem safe_inside (x : Word) (h : safe x) : insideFrame x := by
  by_cases he : x = []
  · subst x
    exact h
  intro hh
  apply h
  rw [frames_of_ne_nil he]
  exact List.mem_cons_of_mem _ hh

theorem next_payload (x : Word) (h : insideFrame (true::x)) : pending x := by
  cases x
  · trivial
  exact h

theorem parser_induction (A : Type*) [AddCommGroup A] (n : ℕ) :
    Vanish A insideFrame n (n/2) ∧
      Vanish A eitherState n ((n-1)/2) ∧
      Vanish A bothStates n ((n+1)/2) := by
  induction n with
  | zero => exact ⟨Vanish.trivial _,Vanish.trivial _,Vanish.trivial _⟩
  | succ n ih =>
    obtain ⟨hu,hc,hb⟩ := ih
    refine ⟨Vanish.step hc hb ?_ ?_ (by omega) (by omega),
      Vanish.step hc hu ?_ ?_ (by omega) (by omega),
      Vanish.step hu (Vanish.empty (r := ((n+1)+1)/2)) ?_ ?_ (by omega) le_rfl⟩
    · exact fun x h => h.elim (fun ht => Or.inr (next_payload x ht))
        (fun hf => Or.inl (safe_inside x hf))
    · exact fun x ht hf => ⟨hf,next_payload x ht⟩
    · rintro x ((ht|ht)|(hf|hf))
      · exact Or.inr (next_payload x ht)
      · exact Or.inl ht
      · exact Or.inl (safe_inside x hf)
      exact Or.inl hf
    · exact fun x _ hf => hf.elim (safe_inside x) (fun h => h)
    · exact fun x h => h.elim (fun ht => ht.2) (fun hf => hf.2)
    exact fun x _ hf => hf.1 (PrefixGeometry.empty_frame x)

theorem sat_vanish (A : Type*) [AddCommGroup A] (n : ℕ) :
    Vanish A (fun x => x ∈ sat.language) n (n/2) := by
  intro g k hg hk hs
  refine (parser_induction A n).1 hg hk (fun x hx hn => safe_inside x ?_)
  have hp : x ∈ sat.language := hs x hx hn
  rw [Description.accepts] at hp
  obtain ⟨w,_,he⟩ := hp
  exact fun hz => Bool.false_ne_true ((PrefixGeometry.rejected hz w).symm.trans he)


end CloudGeometry

end QGCT.Cycles
