module

public import QGCT.Cycles.SatAnchorParity

/-!
# A second description on the same input and witness spaces

The changed rows are canonical encodings of successful witnesses for
another description. Each changed row has its verifier bit negated.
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

def width (k : ℕ) := 79+61*k

def carry (k : ℕ) (v : List Bool) :=
  stripe k ++ (v ++ List.replicate (74+56*k) true)

def extract (k : ℕ) (w : List Bool) := (w.drop (stripe k).length).take k

theorem extract_carry (k : ℕ) (v : List Bool) (hv : v.length = k) : extract k (carry k v) = v := by
  rw [extract,carry,List.drop_left' rfl,List.take_left' hv]

theorem carry_length (k : ℕ) (v : List Bool) (hv : v.length = k) :
    (carry k v).length = width k := by
  simp [carry,hv,width,stripe_length]
  omega

theorem carry_last (k : ℕ) (v : List Bool) : (carry k v).getLast? = some true := by
  simp [carry,List.getLast?_append,List.getLast?_replicate]

theorem shape (y z : List Bool) (h : z.length = y.length) : (pack y z).length = width y.length := by
  rw [pack_length,h,width]
  omega

theorem carry_time :
    ComputableInPolyTime (fun p : ℕ × List Bool => carry p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have h := stripe_time
  unfold carry
  fun_prop

theorem extract_time :
    ComputableInPolyTime (fun p : ℕ × List Bool => extract p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have h := stripe_time
  unfold extract
  fun_prop

def event (B : Description) (x w : List Bool) : Bool :=
  let y := data x
  let z := control x
  let v := extract y.length w
  (x == pack y z) && (z.length == y.length) && (v.length == y.length) &&
    (w == carry y.length v) && B.check (y,v)

theorem event_time (B : Description) :
    ComputableInPolyTime (fun p : List Bool × List Bool => event B p.1 p.2)
      (encProd encBits encBits) encBool := by
  have hf := ComputableInPolyTime.fst encBits encBits
  have hs := ComputableInPolyTime.snd encBits encBits
  have hy := data_time.comp hf
  have hz := control_time.comp hf
  have hk := ComputableInPolyTime.length_bits.comp hy
  have hv := extract_time.comp (hk.prod hs)
  have ha := hf.beq (pack_time.comp (hy.prod hz))
  have hb := (ComputableInPolyTime.length_bits.comp hz).beq hk
  have hc := (ComputableInPolyTime.length_bits.comp hv).beq hk
  have hd := hs.beq (carry_time.comp (hk.prod hv))
  have he := B.efficient.comp (hy.prod hv)
  have h1 := ComputableInPolyTime.bool_and.comp (ha.prod hb)
  have h2 := ComputableInPolyTime.bool_and.comp (h1.prod hc)
  have h3 := ComputableInPolyTime.bool_and.comp (h2.prod hd)
  exact ComputableInPolyTime.bool_and.comp (h3.prod he)

theorem event_iff (B : Description) (x w : List Bool) :
    event B x w = true ↔ ∃ y z v, x = pack y z ∧ z.length = y.length ∧
      v.length = y.length ∧ w = carry y.length v ∧ B.check (y,v) = true := by
  simp only [event,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨hx,hz⟩,hv⟩,hw⟩,he⟩
    exact ⟨_,_,_,hx,hz,hv,hw,he⟩
  rintro ⟨y,z,v,rfl,hz,hv,rfl,he⟩
  simp only [data_pack,control_pack,extract_carry _ v hv]
  exact ⟨⟨⟨⟨trivial,hz⟩,hv⟩,trivial⟩,he⟩

def compare (B : Description) : Description where
  length := Polynomial.X
  check p := sat.check p ^^ event B p.1 p.2
  efficient := ComputableInPolyTime.bool_xor.comp (sat.efficient.prod (event_time B))

theorem compare_check (B : Description) (x w : List Bool) :
    (compare B).check (x,w) = (sat.check (x,w) ^^ event B x w) := rfl

theorem compare_length (B : Description) : (compare B).length = Polynomial.X := rfl

end Anchor

end PrefixGeometry

end QGCT.Cycles
