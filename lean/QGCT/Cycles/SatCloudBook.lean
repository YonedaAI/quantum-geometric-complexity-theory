module

public import QGCT.Cycles.SatCloudRecordCost

/-!
# Fixed-width records at any prescribed accuracy

The number of contexts with at most n raw bits is bounded by a
constant times two to the power (1+4/q)n/8. The constant can depend
on q. The statement requires no efficient representation.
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

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

namespace Summary
variable {w u v z : Word} {A B : CNF ℕ} {C D : Clause ℕ} {τ : ℕ → Bool}

def width (q n : ℕ) :=
  ((q+4)*(n+11) + 8*threshold q + 8*q*(q+2))/(8*q)

theorem fits (hq : 1 ≤ q) {X : Content} (hx : 8*X.cost ≤ n+11) :
    (rawCode q X).length ≤ width q n := by
  rw [width,Nat.le_div_iff_mul_le (by positivity)]
  nlinarith only [Nat.mul_le_mul_left (q+4) hx,raw_cost hq X]

def count (q n : ℕ) := width q n + 1 + 2^(2^threshold q)

abbrev Book (q n : ℕ) := BitString (width q n+1) × (BitString (2^threshold q) → Bool)

theorem book_card (q n : ℕ) : Fintype.card (Book q n) = 2^count q n := by
  simp only [Book,Fintype.card_prod,BitString,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,count,pow_add]

theorem bits_eq (hx : x.length = n) (hy : y.length = n)
    (he : PolynomialPanel.bits n x = PolynomialPanel.bits n y) : x=y := by
  obtain ⟨u,rfl⟩ := QGCT.Catalog.Split.words hx
  obtain ⟨v,rfl⟩ := QGCT.Catalog.Split.words hy
  rw [PolynomialPanel.bits_word,PolynomialPanel.bits_word] at he
  exact congrArg List.ofFn he

def record (q n : ℕ) (X : Content) : Book q n :=
  (PolynomialPanel.bits (width q n+1) (fixed (width q n) (rawCode q X)),
    table (threshold q) X.closed)

theorem record_same {X Y : Content} (hq : 1 ≤ q) (hx : 8*X.cost ≤ n+11)
    (hy : 8*Y.cost ≤ n+11) (he : record q n X = record q n Y) : Same X Y := by
  have h := fixed_inj (width q n) (bits_eq (fixed_length (fits hq hx))
    (fixed_length (fits hq hy)) (congrArg Prod.fst he))
  obtain ⟨hh,hp⟩ := cnf_code q _ _ _ _ h
  have hd := (packet_code q X.digits Y.digits [] [] (by simpa only [List.append_nil] using hp)).1
  exact same_of_records hd hh (congrArg Prod.snd he)

def available (u : Book q n) (X : Content) := 8*X.cost ≤ n+11 ∧ record q n X = u

def representative (u : Book q n) : Content :=
  if he : ∃ X, available u X then he.choose else ⟨[],[],[]⟩

theorem representative_same (hq : 1 ≤ q) {X : Content} (hx : 8*X.cost ≤ n+11) :
    Same (representative (record q n X)) X := by
  have he : ∃ Y, available (record q n X) Y := ⟨_,hx,rfl⟩
  rw [representative,dite_eq_left he]
  exact record_same hq he.choose_spec.1 hx he.choose_spec.2

def compatible (i : Book q k) (j : Book q m) (F : Flags) :=
  ∃ τ, CNF.eval τ (join (representative i) (representative j) F) = true

theorem compatible_iff (hq : 1 ≤ q) (hx : x.length = k) (hy : y.length = m) :
    compatible (record q k (left x)) (record q m (right (mode x) y)) (flags (mode x) y) ↔
      x ++ y ∈ sat.language := by
  have hu : 8*(left x).cost ≤ k+11 := (left_cost x).trans (by omega)
  have hv : 8*(right (mode x) y).cost ≤ m+11 := by rw [← hy];exact right_cost _ _
  rw [semantics,join_eq,compatible]
  exact exists_congr (fun τ => by rw [(representative_same hq hu).joined
    (representative_same hq hv) _ τ])


end Summary

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
