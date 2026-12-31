module

public import QGCT.Masking.QuerySignalAffine

/-!
# Direct sums and sparse controls in the derivative tree model
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

open Cslib.Circuits

def parts (n m : ℕ) : BitString (n+m) ≃ BitString n × BitString m :=
  ⟨fun x => (front n m x,back n m x),fun z => Fin.append z.1 z.2,append_front_back,
    fun z => by simp⟩

theorem append_shift (a x : BitString n) (b y : BitString m) :
    Fin.append (shift a x) (shift b y) = shift (Fin.append a b) (Fin.append x y) := by
  apply (parts n m).injective
  apply Prod.ext
  · change front n m (Fin.append (shift a x) (shift b y)) =
      shift (front n m (Fin.append a b)) (front n m (Fin.append x y))
    simp
  change back n m (Fin.append (shift a x) (shift b y)) =
    shift (back n m (Fin.append a b)) (back n m (Fin.append x y))
  simp

def split_chart (P : Chart n m) (p : ℕ) : Chart (n+p) (m+p) where
  drop x := Fin.append (P.drop (front n p x)) (back n p x)
  lift x := Fin.append (P.lift (front m p x)) (back m p x)
  down x y := by
    rw [← append_shift,← P.down]
    rfl
  up x y := by
    rw [← append_shift,← P.up]
    rfl
  section_id x := by simp [P.section_id]

def split_xor (f : BooleanFunction n) (g : BooleanFunction p) : BooleanFunction (n+p) :=
  fun x => f (front n p x) ^^ g (back n p x)

theorem split_tree (hf : Low (r+2) f) (g : BooleanFunction p) (hm : 0<m) (hn : m ≤ n) :
    Tree (m+p) r (split_xor f g) := by
  induction r generalizing f g with
  | zero =>
    obtain ⟨P,hP⟩ := affine_chart hf hm hn
    refine ⟨split_chart P p,fun x y he => ?_⟩
    have hu := congrArg (front m p) he
    have hv := congrArg (back m p) he
    simp only [split_chart,front_append,back_append] at hu hv
    rw [split_xor,split_xor,hP _ _ hu,hv]
  | succ r ih =>
    intro a _
    have hh : diff (split_xor f g) a =
        split_xor (diff f (front n p a)) (diff g (back n p a)) := by
      funext x
      simp only [diff,combine,translates,split_xor]
      exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
        ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _
    rw [hh]
    exact ih (hf _) _

theorem split_size (f : BooleanFunction n) (g : BooleanFunction p) :
    size (split_xor f g) ≤ size f + size g + 4 := by
  apply (Boolean.complexity_xor_le (f ∘ front n p) (g ∘ back n p)).trans
  exact Nat.add_le_add_right (Nat.add_le_add (complexity_pad p f)
    (complexity_select g (Fin.natAdd n))) _

def trigger (p : ℕ) : BooleanFunction (p+1) := fun x => decide (x = push true (origin p))

theorem trigger_size (p : ℕ) : size (trigger p) ≤ 2*(p+1)+1 :=
  (Boolean.synthesis_minterm id (push true (origin p))).complexity_le

def branch (f g : BooleanFunction n) (p : ℕ) : BooleanFunction (n+(p+1)) :=
  fun x => if rest (back n (p+1) x) = origin p then
    f (front n (p+1) x) ^^ back n (p+1) x 0 else g (front n (p+1) x)

theorem branch_same (g : BooleanFunction n) (p : ℕ) :
    branch g g p = split_xor g (trigger p) := by
  funext x
  rw [branch,split_xor,trigger]
  generalize back n (p+1) x = y
  rw [← Noise.push_rest y]
  simp only [Noise.rest_push]
  have hu (a : Bool) (x : BitString p) : push a x = push true (origin p) ↔
      a = true ∧ x = origin p := by
    refine ⟨fun h => ⟨congrFun h 0,by simpa using congrArg rest h⟩,?_⟩
    rintro ⟨rfl,rfl⟩
    rfl
  cases y 0 <;> by_cases h : rest y = origin p <;> simp [h,hu]

theorem branch_injective (g : BooleanFunction n) (p : ℕ) :
    Function.Injective (fun f => branch f g p) := by
  intro f f' he
  funext x
  simpa [branch] using congrFun he (Fin.append x (push false (origin p)))

end Coherent.Quotients.Fusion

end QGCT.Masking
