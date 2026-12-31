module

public import QGCT.Cycles.SatCloudSegment

/-!
# Placing two independent controls at prescribed raw coordinates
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

structure Slots (n b r i j : ℕ) where
  u : Bool
  v : Bool
  w : Bool
  used : u = true ∨ v = true ∨ w = true
  left : width b r u+5 ≤ i
  middle : i+(width b r v+5) ≤ j
  right : j+(width b r w+5) ≤ n

variable {i j : ℕ}

theorem available (hi : 5 ≤ i) (hj : i+5 ≤ j) (hn : j+5 ≤ n)
    (hs : 3*(r*(8*b+19)+5) ≤ n) : Nonempty (Slots n b r i j) := by
  by_cases hu : r*(8*b+19)+5 ≤ i
  · exact ⟨⟨true,false,false,Or.inl rfl,hu,hj,hn⟩⟩
  by_cases hv : i+(r*(8*b+19)+5) ≤ j
  · exact ⟨⟨false,true,false,Or.inr (Or.inl rfl),hi,hv,hn⟩⟩
  exact ⟨⟨false,false,true,Or.inr (Or.inr rfl),hi,hj,by rw [width,ite_eq_left rfl];omega⟩⟩

def Slots.word (S : Slots n b r i j) (z : BitString r) :=
  segment b i z S.u ++ (segment b (j-i) z S.v ++ (segment b (n-j) z S.w ++ []))

def Slots.cnf (S : Slots n b r i j) (z : BitString r) :=
  piece b i z S.u ++ (piece b (j-i) z S.v ++ (piece b (n-j) z S.w ++ []))

theorem Slots.lengths (S : Slots n b r i j) (hr : r ≤ 2^b) (z : BitString r) :
    (segment b i z S.u).length = i ∧ (segment b (j-i) z S.v).length = j-i ∧
      (segment b (n-j) z S.w).length = n-j := by
  have hm := S.middle
  have ht := S.right
  exact ⟨segment_length _ _ hr S.left,segment_length _ _ hr (by omega),
    segment_length _ _ hr (by omega)⟩

theorem Slots.length (S : Slots n b r i j) (hr : r ≤ 2^b) (z : BitString r) :
    (S.word z).length = n := by
  obtain ⟨h₁,h₂,h₃⟩ := S.lengths hr z
  have hm := S.middle
  have ht := S.right
  simp only [word,List.length_append,List.length_nil,h₁,h₂,h₃]
  omega

theorem Slots.decode (S : Slots n b r i j) (z : BitString r) :
    formula (S.word z) = S.cnf z := by
  rw [word,segment_decode,segment_decode,segment_decode,cnf]
  have hh : formula [] = [] := by rw [parse,frames_nil];rfl
  rw [hh]

theorem Slots.stable (S : Slots n b r i j) (z u : BitString r) :
    (S.cnf z).vars = (S.cnf u).vars := by
  have ha (C D : CNF ℕ) : (C ++ D).vars = C.vars ++ D.vars := by simp [CNF.vars]
  simp only [cnf,ha,piece_stable _ _ z u]

theorem Slots.forced (S : Slots n b r i j) (z : BitString r) (τ : ℕ → Bool)
    (h : CNF.eval τ (S.cnf z) = true) : realizes b z τ := by
  simp only [cnf,CNF.eval_append,Bool.and_eq_true] at h
  rcases S.used with he|he|he
  · rw [he] at h
    exact piece_force _ _ _ _ h.1
  · rw [he] at h
    exact piece_force _ _ _ _ h.2.1
  rw [he] at h
  exact piece_force _ _ _ _ h.2.2.1

theorem Slots.separated (S : Slots n b r i j) (hr : r ≤ 2^b) : Separated S.word n := by
  refine ⟨S.length hr,?_,?_⟩
  · intro z
    obtain ⟨τ,h,hτ⟩ := realize b z
    rw [semantics,S.decode]
    refine ⟨τ,?_⟩
    simp only [cnf,CNF.eval_append,piece_eval _ _ z _ _ h hτ,Bool.true_and]
    rfl
  intro z u w hz hu
  let τ (v : BitString r) := SAT.assignment (formula (S.word v)) (List.ofFn w)
  have he : τ z = τ u := by
    unfold τ SAT.assignment
    simp only [S.decode,S.stable z u]
  change CNF.eval (τ z) (formula (S.word z)) = true at hz
  change CNF.eval (τ u) (formula (S.word u)) = true at hu
  rw [S.decode,he] at hz
  rw [S.decode] at hu
  exact funext fun l => (S.forced z _ hz l).symm.trans (S.forced u _ hu l)

theorem Slots.shape (S : Slots n b r i j) (hr : r ≤ 2^b) (z : BitString r) :
    ∃ A B C : Word, A.length = i ∧ i+1+B.length = j ∧
      S.word z = A ++ true :: (B ++ true :: C) := by
  obtain ⟨h₁,h₂,_⟩ := S.lengths hr z
  obtain ⟨B,hB⟩ := segment_head z b (j-i) S.v
  obtain ⟨C,hC⟩ := segment_head z b (n-j) S.w
  rw [hB,List.length_cons] at h₂
  exact ⟨_,B,C,h₁,by omega,by simp only [word,hB,hC,List.append_nil,List.cons_append]⟩

theorem Slots.dark (S : Slots n b r i j) (hr : r ≤ 2^b) (z : BitString r) :
    toggle (S.word z) i ∉ sat.language ∧ toggle (S.word z) j ∉ sat.language ∧
      toggle (toggle (S.word z) i) j ∉ sat.language := by
  let A := segment b i z S.u
  let B := segment b (j-i) z S.v
  let C := segment b (n-j) z S.w ++ []
  obtain ⟨h₁,h₂,_⟩ := S.lengths hr z
  have h₃ : j = A.length + B.length := by
    have hh := S.middle
    unfold A B
    omega
  obtain ⟨y,hy⟩ := segment_head z b (j-i) S.v
  obtain ⟨x,hx⟩ := segment_head z b (n-j) S.w
  have he : toggle (S.word z) i = A ++ (false::y ++ C) := by
    change toggle (A ++ (B ++ C)) i = _
    rw [← show A.length+0 = i by simpa only [Nat.add_zero] using h₁,toggle_append,
      show B = true::y from hy]
    rfl
  have hm : toggle (S.word z) j = A ++ (B ++ (false::x ++ [])) := by
    change toggle (A ++ (B ++ C)) j = _
    rw [h₃,toggle_append,← Nat.add_zero B.length,toggle_append]
    unfold C
    rw [hx]
    rfl
  have hd : toggle (toggle (S.word z) i) j = A ++ (false::y ++ toggle C 0) := by
    have ht : B.length = (false::y).length+0 := by unfold B;rw [hy];simp
    rw [he,h₃,toggle_append,ht,toggle_append]
  rw [hm,hd,he]
  exact ⟨fun h => starts_dark _ (segment_dark h),
    fun h => starts_dark _ (segment_dark (segment_dark h)),
    fun h => starts_dark _ (segment_dark h)⟩

end Positions

end Suffix

end CloudGeometry

end QGCT.Cycles
