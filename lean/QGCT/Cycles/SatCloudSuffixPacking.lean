module

public import QGCT.Cycles.SatCloudSuffixWitness

/-!
# Exact-length simultaneous suffix families

One binary vector chooses all variable-length restrictions. Padding
uses two larger names and depends only on the suffix length.
The whole raw suffix remains contiguous and unchanged.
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


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

def repetitions (b a : ℕ) := (3*(a-(8*b+35)))%8
def extension (b a : ℕ) := (a-(8*b+35)-repetitions b a*(8*b+27))/8

theorem pad_exact (b a : ℕ) (ha : 64*b+224 ≤ a) :
    paddingSize b (repetitions b a) (extension b a) = a := by
  let p := repetitions b a
  have hp : p ≤ 7 := by unfold p repetitions;omega
  have he := Nat.mul_le_mul_right (8*b+27) hp
  have hm : p = (3*(a-(8*b+35)))%8 := rfl
  have hr : p*(8*b+27) = 8*(p*(b+3))+3*p := by ring
  change p*(8*b+27)+(8*b+35+8*((a-(8*b+35)-p*(8*b+27))/8)) = a
  omega

def margin (b r : ℕ) := r*(8*b+19) + 64*b+224
def remaining (b r n s : ℕ) := n - s - r*(8*b+19)

def tailPrefix (b r n s : ℕ) :=
  let a := remaining b r n s
  encCNF (highPad b (repetitions b a) (extension b a))

def prefixWord (b n : ℕ) (z : BitString r) (s : ℕ) :=
  encCNF (pins b z) ++ tailPrefix b r n s

theorem prefix_length (z : BitString r) {s : ℕ} (hr : r ≤ 2^b)
    (hs : s + margin b r ≤ n) :
    (prefixWord b n z s).length + s = n := by
  rw [prefixWord,List.length_append,pins_length _ hr]
  unfold tailPrefix
  rw [padding_length,pad_exact]
  · unfold remaining margin at *
    omega
  unfold remaining margin at *
  omega

def prefixFamily (hb : m/8 ≤ b) (hr : r ≤ 2^b) (hn : m + margin b r ≤ n) :
    Family (BitString r) n m where
  pre z := prefixWord b n z
  lengths z s hs := prefix_length z hr (by omega)
  correct z x hx := suffix_truth z _ _ x ((Nat.div_le_div_right hx).trans hb) hr
  disjoint i j x y w _ _ h₁ h₂ := by
    rw [prefixWord,List.append_assoc] at h₁ h₂
    exact prefix_disjoint h₁ h₂

def badPrefixes (f : Word → Bool) (b r n m : ℕ) (c : Bool) :=
  univ.filter fun z : BitString r => ¬ Exact f m (prefixWord b n z) c

theorem alternative (f : Word → Bool) (hm : 2 ≤ m)
    (hb : m/8 ≤ b) (hr : r ≤ 2^b) (hn : m + margin b r ≤ n)
    {M : ℕ} (hM : 2*M < 2^r) :
    (∃ z > M, Nonempty (Cloud f n z)) ∨
    ∃ c : Bool, Unified f n c ∧ (badPrefixes f b r n m c).card ≤ M :=
  (prefixFamily hb hr hn).alternative f hm (by simpa [BitString] using hM)

theorem obstruction (hm : 2 ≤ m)
    (hb : m/8 ≤ b) (hr : r ≤ 2^b) (hn : m + margin b r ≤ n)
    {M : ℕ} (hM : 2*M < 2^r) (h : ¬ Contains f n m) :
    ∃ z > M, Nonempty (Cloud f n z) :=
  (prefixFamily hb hr hn).obstruction hm (by simpa [BitString] using hM) h

theorem saturation (ha : Assisted f d) (hm : 2 ≤ m)
    (hb : m/8 ≤ b) (hr : r ≤ 2^b) (hn : m + margin b r ≤ n)
    (hh : 2*(36*(n+1)^(d*2)) < 2^r) :
    ∃ c : Bool, Unified f n c ∧ (badPrefixes f b r n m c).card ≤ 36*(n+1)^(d*2) :=
  (prefixFamily hb hr hn).rigidity ha hm (by simpa [BitString] using hh)


end Suffix

end CloudGeometry

end QGCT.Cycles
