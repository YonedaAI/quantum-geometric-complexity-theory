module

public import QGCT.Holography.Character
public import QGCT.Relay.Dichotomy

/-!
# The simultaneous signs of all SAT witness oracles with one public label
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Joint

open Cslib Cslib.Encoding Cslib.Complexity QGCT.Prefix
open QGCT.Deletion (Word)
open Turing.MultiTapeTM QGCT.Holography
open QGCT.Langlands.Arithmetic Matrix
variable {n r : ℕ} {f : Word → Bool} {b : Bool}

def replies (f : Word → Bool) (n : ℕ) (b : Bool) (w x : BitString n) : Bool :=
  if f (List.ofFn x) = b then Relay.row n (List.ofFn x) w else false

def classes (f : Word → Bool) (n : ℕ) (b : Bool) :=
  univ.image (replies f n b)

/-- One basis vector per *distinct* joint sign pattern, omitting multiplicities. -/
abbrev Sector (f : Word → Bool) (n : ℕ) (b : Bool) := ↥(classes f n b)

def sector (f : Word → Bool) (b : Bool) (w : BitString n) : Sector f n b :=
  ⟨replies f n b w,mem_image_of_mem _ (mem_univ _)⟩

instance (f : Word → Bool) (n : ℕ) (b : Bool) : Nonempty (Sector f n b) :=
  ⟨sector f b (fun _ => false)⟩

def phase (f : Word → Bool) (n : ℕ) (b : Bool) (x : BitString n) (i : Sector f n b) :=
  i.val x

theorem separates (f : Word → Bool) (n : ℕ) (b : Bool) : Separates (phase f n b) := by
  intro i j h
  by_contra! he
  exact h (Subtype.ext (funext he))

/-- A label containing an input at which all witnesses are rejected. -/
def Dark (f : Word → Bool) (n : ℕ) (b : Bool) :=
  ∃ x : Word, x.length = n ∧ f x = b ∧ ∀ w, Relay.row n x w = false

def width (f : Word → Bool) (n : ℕ) (b : Bool) := Fintype.card (Sector f n b)

theorem full_length {x : Word} (hx : x.length = n) : ∃ u : BitString n, List.ofFn u = x := by
  subst n
  exact ⟨x.get, List.ofFn_get x⟩

theorem dark_cloud (C : Relay.Cloud f n r) : Dark f n (f C.base) :=
  ⟨C.base,C.base_length,rfl,C.off⟩

theorem cloud_width (C : Relay.Cloud f n r) : r ≤ width f n (f C.base) := by
  choose w hw using C.on
  let code (i : Fin r) := sector f (f C.base) (w i)
  have hi : Function.Injective code := by
    intro i j he
    obtain ⟨u,hu⟩ := full_length (C.sample_length i)
    have ht : replies f n (f C.base) (w i) u = replies f n (f C.base) (w j) u :=
      congrArg (fun a : Sector f n (f C.base) => a.val u) he
    simp only [replies,hu,C.same,↓reduceIte,hw] at ht
    exact C.orthogonal i j _ ht.symm (hw j)
  simpa only [Fintype.card_fin,width] using Fintype.card_le_of_injective _ hi
end QGCT.Joint
