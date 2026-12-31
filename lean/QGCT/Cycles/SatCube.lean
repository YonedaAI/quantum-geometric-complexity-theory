module

public import QGCT.Cycles.SatTag
public import QGCT.Cycles.ProfileMoments

/-!
# Proper input markings of a Boolean verifier

A pool can retain the output, every witness bit and all but one input bit.
We compare the resulting joint tables using a separate permutation per
pool. The permutations need not agree on intersections.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

abbrev Coordinates (n r : ℕ) := Option (Fin n ⊕ Fin r)
abbrev Predicate (n r : ℕ) := BitString n → BitString r → Bool
abbrev Pair (n r : ℕ) := BitString n × BitString r

def label (f : Predicate n r) (u : Pair n r) : Coordinates n r → Bool
  | none => f u.1 u.2
  | some (.inl j) => u.1 j
  | some (.inr j) => u.2 j

def inputMark (j : Fin n) : Coordinates n r := some (.inl j)

def agrees (f g : Predicate n r) (S : Set (Coordinates n r)) :=
  Balanced (tables (label f) (label g)) S

def proper (f g : Predicate n r) :=
  ∀ j : Fin n, agrees f g {a | a ≠ inputMark j}

def toggle (j : Fin n) (x : BitString n) : BitString n :=
  fun i => if i = j then !(x i) else x i

theorem toggle_twice (j : Fin n) (x : BitString n) :
    toggle j (toggle j x) = x := by
  funext i
  by_cases h : i = j <;> simp [toggle,h]

theorem toggle_ne (j : Fin n) (x : BitString n) :
    toggle j x ≠ x := by
  intro he
  simpa [toggle] using congrFun he j

theorem toggle_parity (j : Fin n) (x : BitString n) :
    parityBit (List.ofFn (toggle j x)) = !parityBit (List.ofFn x) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := x), parity_cons, parity_cons]
    cases j using Fin.cases with
    | zero => simp [toggle]
    | succ j =>
      have he : (fun i => toggle j.succ x i.succ) =
          toggle j (fun i => x i.succ) := by
        funext i
        simp [toggle]
      rw [he, ih]
      simp [toggle, Ne.symm (Fin.succ_ne_zero j)]

theorem connected {P : BitString n → Prop} {x : BitString n} (hx : P x)
    (hs : ∀ (y : BitString n) (j : Fin n), P y → P (toggle j y)) (y : BitString n) :
    P y := by
  let z (s : Finset (Fin n)) := fun i => if i ∈ s then y i else x i
  have hi (s : Finset (Fin n)) : P (z s) := by
    induction s using Finset.induction_on with
    | empty => simpa [z]
    | @insert j s hj ih =>
      by_cases h : y j = x j
      · have he : z (insert j s) = z s := by
          funext i
          by_cases hij : i = j
          · subst i
            simp [z,h,hj]
          simp [z,hij]
        exact he.symm ▸ ih
      have he : z (insert j s) = toggle j (z s) := by
        funext i
        by_cases hij : i = j
        · subst i
          simp [z,toggle,hj]
          cases a : y j <;> cases b : x j <;> simp_all
        simp [z,toggle,hij]
      rw [he]
      exact hs _ j ih
  simpa [z] using hi univ

theorem same_or_toggle {x y : BitString n} {j : Fin n}
    (h : ∀ i, i ≠ j → x i = y i) : y = x ∨ y = toggle j x := by
  by_cases hj : x j = y j
  · left
    exact funext fun i => if hi : i = j then hi.symm ▸ hj.symm else (h i hi).symm
  right
  funext i
  by_cases hi : i = j
  · subst i
    simp [toggle]
    cases a : x j <;> cases b : y j <;> simp_all
  simp [toggle, hi, h i hi]

variable {f g : Predicate n r}

theorem forced_swap (h : proper f g) (j : Fin n) {x : BitString n} {w : BitString r}
    (hd : f x w ≠ g x w) :
    f (toggle j x) w = g x w ∧ g (toggle j x) w = f x w := by
  obtain ⟨π,hπ⟩ := h j
  have ho (u : Pair n r) : f u.1 u.2 = g (π u).1 (π u).2 :=
    hπ u none (by simp [inputMark])
  have hp (x : BitString n) :
      π (x,w) = (x,w) ∨ π (x,w) = (toggle j x,w) := by
    have hw : (π (x,w)).2 = w := by
      funext i
      exact (hπ (x,w) (some (.inr i)) (by simp [inputMark])).symm
    have hx (i : Fin n) (hi : i ≠ j) : x i = (π (x,w)).1 i :=
      hπ (x,w) (inputMark i) (by simp [inputMark,hi])
    rcases same_or_toggle hx with he|he
    · exact .inl (Prod.ext he hw)
    exact .inr (Prod.ext he hw)
  have ha := ho (x,w)
  have hb := ho (toggle j x,w)
  rcases hp x with he|he
  · rw [he] at ha
    exact (hd ha).elim
  rw [he] at ha
  rcases hp (toggle j x) with hf|hf
  · exact (toggle_ne j x (congrArg Prod.fst (π.injective (hf.trans he.symm)))).elim
  rw [toggle_twice] at hf
  rw [hf] at hb
  exact ⟨hb,ha.symm⟩

def exceptional (f g : Predicate n r) (w : BitString r) := ∃ x, f x w ≠ g x w

def parityDifference (f g : Predicate n r) :=
  ∀ w, exceptional f g w → ∃ b : Bool,
    ∀ x, f x w = (parityBit (List.ofFn x) ^^ b) ∧ g x w = !f x w

theorem proper_forces_parity (h : proper f g) : parityDifference f g := by
  intro w hw
  obtain ⟨x,hx⟩ := hw
  let b := parityBit (List.ofFn x) ^^ f x w
  refine ⟨b, connected (x := x) ?_ ?_⟩
  · constructor
    · simp [b]
    cases a : f x w <;> cases c : g x w <;> simp_all
  intro y j hy
  obtain ⟨hy1,hy2⟩ := hy
  have hd : f y w ≠ g y w := by simp [hy2]
  obtain ⟨ha,hb⟩ := forced_swap h j hd
  simp [ha,hb,hy2,hy1,toggle_parity]

def localSwap (f g : Predicate n r) (j : Fin n) (u : Pair n r) : Pair n r :=
  if exceptional f g u.2 then (toggle j u.1,u.2) else u

theorem localSwap_involutive (f g : Predicate n r) (j : Fin n) :
    Function.Involutive (localSwap f g j) := by
  intro u
  by_cases h : exceptional f g u.2 <;> simp [localSwap, h, toggle_twice]

theorem proper_of_parity (h : parityDifference f g) : proper f g := by
  intro j
  refine ⟨(localSwap_involutive f g j).toPerm, ?_⟩
  rintro ⟨x,w⟩ a ha
  change label f (x,w) a = label g (localSwap f g j (x,w)) a
  change a ≠ inputMark j at ha
  by_cases he : exceptional f g w
  · obtain ⟨b,hb⟩ := h w he
    simp only [localSwap, he, ite_true]
    rcases a with _|i|i
    · simp only [label,(hb _).2,(hb _).1,toggle_parity]
      simp
    · have hi : i ≠ j := by simpa [inputMark] using ha
      simp [label,toggle,hi]
    rfl
  have hx : f x w = g x w := by_contra fun hn => he ⟨x,hn⟩
  rcases a with _|i|i <;> simp [localSwap,he,label,hx]

/-- The only changes invisible to every proper input marking occur on
whole parity slices of fixed witnesses. -/
theorem proper_iff (f g : Predicate n r) : proper f g ↔ parityDifference f g :=
  ⟨proper_forces_parity, proper_of_parity⟩

end PrefixGeometry

end QGCT.Cycles
