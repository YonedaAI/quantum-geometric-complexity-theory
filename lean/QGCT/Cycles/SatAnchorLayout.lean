module

public import QGCT.Cycles.SatAnchorSwitch

/-!
# Disjoint physical coordinate sets for the encoded controls

Each position is either independent of the controls or a function of
just one control independent of the payload. This is checked on the raw
CSLib bit encoding, with no abstract input labels added.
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

namespace Anchor

open Cslib.Logic.PL
open QGCT.Catalog.Split (atom concat atom_length)
variable {B D : Description}

abbrev Layout := List Bool → List Bool → List Bool

def localAt (F : Layout) (k p : ℕ) :=
  (∀ y z z', z.length = k → z'.length = k → (F y z)[p]? = (F y z')[p]?) ∨
  ∃ j < k, ∃ f : Bool → Option Bool,
    ∀ y z, z.length = k → (F y z)[p]? = f (z.getD j false)

def localBits (F : Layout) (k : ℕ) := ∀ p, localAt F k p

theorem local_data (k : ℕ) (f : List Bool → List Bool) :
    localBits (fun y _ => f y) k := fun _ => Or.inl (fun _ _ _ _ _ => rfl)

theorem local_append {F G : Layout} {k t : ℕ} (hF : localBits F k) (hG : localBits G k)
    (ht : ∀ y z, z.length = k → (F y z).length = t) :
    localBits (fun y z => F y z ++ G y z) k := by
  intro p
  by_cases hp : p < t
  · have he (y z : List Bool) (hz : z.length = k) :
        (F y z ++ G y z)[p]? = (F y z)[p]? :=
      List.getElem?_append_left (by rwa [ht y z hz])
    rcases hF p with hf|⟨j,hj,f,hf⟩
    · exact Or.inl fun y z z' hz hz' =>
        (he y z hz).trans ((hf y z z' hz hz').trans (he y z' hz').symm)
    exact Or.inr ⟨j,hj,f,fun y z hz => (he y z hz).trans (hf y z hz)⟩
  have he (y z : List Bool) (hz : z.length = k) :
      (F y z ++ G y z)[p]? = (G y z)[p-t]? := by
    rw [List.getElem?_append_right (show (F y z).length ≤ p by rw [ht y z hz];omega),ht y z hz]
  rcases hG (p-t) with hg|⟨j,hj,f,hg⟩
  · exact Or.inl fun y z z' hz hz' =>
      (he y z hz).trans ((hg y z z' hz hz').trans (he y z' hz').symm)
  exact Or.inr ⟨j,hj,f,fun y z hz => (he y z hz).trans (hg y z hz)⟩

theorem local_flat (f : Bool → List Bool) {t : ℕ} (ht : ∀ b, (f b).length = t) (k : ℕ) :
    localBits (fun _ z => z.flatMap f) k := by
  induction k with
  | zero =>
    intro p
    exact Or.inl fun y z z' hz hz' => by
      rw [List.length_eq_zero_iff.mp hz,List.length_eq_zero_iff.mp hz']
  | succ k ih =>
    intro p
    by_cases hp : p < t
    · refine Or.inr ⟨0,by omega,fun b => (f b)[p]?,?_⟩
      rintro y (_|⟨b,z⟩) hz
      · simp at hz
      exact List.getElem?_append_left (by rw [ht];exact hp)
    have he (b : Bool) (z : List Bool) : ((b::z).flatMap f)[p]? = (z.flatMap f)[p-t]? := by
      rw [List.flatMap_cons,List.getElem?_append_right (show (f b).length ≤ p by rw [ht];omega),ht]
    rcases ih (p-t) with hm|⟨j,hj,g,hg⟩
    · left
      rintro y (_|⟨b,z⟩) (_|⟨c,z'⟩) hz hz' <;> simp only [List.length_nil,List.length_cons] at hz hz'
      · omega
      · omega
      · omega
      rw [he,he]
      exact hm y z z' (by omega) (by omega)
    refine Or.inr ⟨j+1,by omega,g,?_⟩
    rintro y (_|⟨b,z⟩) hz
    · simp at hz
    rw [he]
    exact hg y z (Nat.succ.inj hz)

def glyph (b : Bool) :=
  (delimit (encProd encNat encBool (0,b))).flatMap fun t => [true,t]

theorem glyph_length (b : Bool) : (glyph b).length = 10 := by cases b <;> rfl

theorem signs_word (b : Bool) (z : List Bool) :
    encCNF [signs b z] = glyph b ++ z.flatMap glyph ++ [false] := by
  change delimit ((signs b z).flatMap (delimit ∘ encProd encNat encBool)) ++ [] = _
  rw [List.append_nil,signs,List.flatMap_cons,List.flatMap_map,delimit,List.flatMap_append,
    List.flatMap_assoc]
  rfl

theorem run_word (z : List Bool) : encCNF (run z) = z.flatMap (fun b => encCNF (block b)) := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    rw [show run (b::z) = block b ++ run z from List.flatMap_cons,concat,ih,List.flatMap_cons]

theorem glyphs_length (z : List Bool) : (z.flatMap glyph).length = 10*z.length := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    rw [List.flatMap_cons,List.length_append,glyph_length,ih,List.length_cons]
    omega

theorem local_signs (k : ℕ) : localBits (fun _ z => encCNF [signs false z]) k := by
  have h : localBits (fun _ z => (glyph false ++ z.flatMap glyph) ++ [false]) k := by
    have h1 := local_append (local_data k (fun _ => glyph false))
      (local_flat _ glyph_length k) (fun _ _ _ => glyph_length false)
    refine local_append (t := 10+10*k) h1 (local_data k (fun _ => [false])) ?_
    intro y z hz
    rw [List.length_append,glyph_length,glyphs_length,hz]
  simpa only [signs_word] using h

theorem local_run (k : ℕ) : localBits (fun _ z => encCNF (run z)) k := by
  simp only [run_word]
  exact local_flat _ block_length k

theorem local_pack (k : ℕ) : localBits pack k := by
  have he : pack = fun y z => encCNF start ++ (encCNF (run z) ++
      (encCNF (atom 2 false) ++ (encCNF [signs false z] ++ encCNF [signs true y]))) := by
    funext y z
    rw [← concat,← concat,← concat,← concat,pack,formula,List.append_assoc]
    rfl
  rw [he]
  have ht := local_append (local_signs k) (local_data k (fun y => encCNF [signs true y]))
    (t := 11+10*k) (fun y z hz => by rw [signs_length,hz])
  have hu := local_append (local_data k (fun _ => encCNF (atom 2 false))) ht
    (t := 27) (fun _ _ _ => rfl)
  have hv := local_append (local_run k) hu (t := 41*k) (fun y z hz => by rw [run_length,hz])
  exact local_append (local_data k (fun _ => encCNF start)) hv (t := 30) (fun _ _ _ => rfl)

end Anchor

end PrefixGeometry

end QGCT.Cycles
