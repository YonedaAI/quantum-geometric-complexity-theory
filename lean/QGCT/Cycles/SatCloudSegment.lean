module

public import QGCT.Cycles.SatCloudStencil

/-!
# Aligned intervals with optional independent pins

An interval of length at least five admits a positive aligned filling
beginning with a raw true bit. Flipping just that bit forces an empty
clause. One interval may contain sign pins as well.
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

namespace Positions
open Control.Square

def odd (k : ℕ) := delimit (false :: List.replicate k false)

theorem odd_eval (k : ℕ) (τ : ℕ → Bool) (h : τ 0 = false) :
    CNF.eval τ (formula (odd k)) = true := by
  let s := (false::List.replicate k false)
  have he : frames (odd k) = [s] := by
    simpa only [odd,s,List.append_nil,frames_nil] using frames_delimit_append s []
  have hh : ∃ C : Clause ℕ, clause s = (0,false)::C := by
    rw [clause,show s = _ from rfl,frame_head,List.map_cons]
    exact ⟨_,rfl⟩
  obtain ⟨C,hC⟩ := hh
  rw [parse,he,List.map_cons,List.map_nil,hC]
  simp [Clause.eval,Literal.eval,h]

theorem odd_length (k : ℕ) : (odd k).length = 2*k+3 := by simp [odd]

def fill (k : ℕ) :=
  if k%2 = 1 then odd ((k-3)/2) else odd 0 ++ odd ((k-6)/2)

theorem fill_length (h : 5 ≤ k) : (fill k).length = k := by
  unfold fill
  split
  · rw [odd_length];omega
  rw [List.length_append,odd_length,odd_length];omega

theorem fill_head (k : ℕ) : ∃ y : Word, fill k = true::y := by
  unfold fill
  split <;> exact ⟨_,rfl⟩

theorem fill_decode (k : ℕ) (y : Word) :
    formula (fill k ++ y) = formula (fill k) ++ formula y := by
  have ha : Aligned (fill k) := by
    unfold fill
    split
    · exact aligned_delimit _
    exact (aligned_delimit _).append (aligned_delimit _)
  simp only [parse,ha y,List.map_append]

theorem fill_eval (k : ℕ) (τ : ℕ → Bool) (h : τ 0 = false) :
    CNF.eval τ (formula (fill k)) = true := by
  unfold fill
  split
  · exact odd_eval _ _ h
  have he (l) : formula (odd 0 ++ odd l) = formula (odd 0) ++ formula (odd l) := by
    simp only [parse,odd,aligned_delimit _ _,List.map_append]
  rw [he,CNF.eval_append,odd_eval _ _ h,odd_eval _ _ h];rfl

def pin (b : ℕ) (z : BitString r) (p : Bool) : CNF ℕ := if p then pins b z else []

def width (b r : ℕ) (p : Bool) := if p then r*(8*b+19) else 0

def segment (b k : ℕ) (z : BitString r) (p : Bool) :=
  fill (k-width b r p) ++ encCNF (pin b z p)

theorem segment_length (z : BitString r) (p : Bool) (hr : r ≤ 2^b)
    (hk : width b r p + 5 ≤ k) : (segment b k z p).length = k := by
  have h : (encCNF (pin b z p)).length = width b r p := by
    cases p
    · rfl
    exact pins_length z hr
  rw [segment,List.length_append,fill_length (by omega),h]
  omega

theorem segment_head (z : BitString r) (b k : ℕ) (p : Bool) :
    ∃ y : Word, segment b k z p = true :: y := by
  obtain ⟨y,hy⟩ := fill_head (k-width b r p)
  rw [segment,hy]
  exact ⟨_,rfl⟩

def piece (b k : ℕ) (z : BitString r) (p : Bool) :=
  formula (fill (k-width b r p)) ++ pin b z p

theorem segment_decode (b k : ℕ) (z : BitString r) (p : Bool) (x : Word) :
    formula (segment b k z p ++ x) = piece b k z p ++ formula x := by
  rw [segment,List.append_assoc,fill_decode,read_prefix,piece,List.append_assoc]

theorem piece_stable (b k : ℕ) (z u : BitString r) (p : Bool) :
    (piece b k z p).vars = (piece b k u p).vars := by
  have hh : (pin b z p).vars = (pin b u p).vars := by
    cases p
    · rfl
    exact series_vars (fun _ => rfl)
  have ha (C D : CNF ℕ) : (C ++ D).vars = C.vars ++ D.vars := by simp [CNF.vars]
  rw [piece,piece,ha,ha,hh]

def realizes (b : ℕ) (z : BitString r) (τ : ℕ → Bool) := ∀ i, τ (2^b+i.val) = z i

theorem piece_eval (b k : ℕ) (z : BitString r) (p : Bool) (τ : ℕ → Bool)
    (h : τ 0 = false) (hz : realizes b z τ) : CNF.eval τ (piece b k z p) = true := by
  rw [piece,CNF.eval_append,fill_eval _ _ h,Bool.true_and]
  cases p
  · rfl
  change CNF.eval τ (pins b z) = true
  rw [pins,eval_series]
  exact fun i => (eval_atom ..).mpr (hz i)

theorem piece_force (b k : ℕ) (z : BitString r) (τ : ℕ → Bool)
    (h : CNF.eval τ (piece b k z true) = true) : realizes b z τ := by
  rw [piece,CNF.eval_append,Bool.and_eq_true,pin,ite_eq_left (by rfl),pins,eval_series] at h
  exact fun i => (eval_atom ..).mp (h.2 i)

theorem realize (b : ℕ) (z : BitString r) :
    ∃ τ, τ 0 = false ∧ realizes b z τ := by
  let τ := fun v : ℕ => if h : 2^b ≤ v ∧ v-2^b < r then z ⟨v-2^b,h.2⟩ else false
  refine ⟨τ,dite_eq_right (fun h => (by positivity : 0 < 2^b).not_ge h.1),fun i => ?_⟩
  simp [τ]

theorem segment_dark {b k : ℕ} {z : BitString r} {p : Bool} {x : Word}
    (h : segment b k z p ++ x ∈ sat.language) : x ∈ sat.language := by
  rw [semantics,segment_decode] at h
  obtain ⟨τ,hτ⟩ := h
  rw [CNF.eval_append,Bool.and_eq_true] at hτ
  exact (semantics _).mpr ⟨τ,hτ.2⟩

end Positions

end Suffix

end CloudGeometry

end QGCT.Cycles
