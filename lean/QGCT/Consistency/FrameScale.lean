module

public import QGCT.Consistency.Repair

/-!
# A quadratic bound at every length from 315 onward

The binary preamble costs 80 symbols. Existing exact padding then
uses at most another 203 symbols beyond the two varying names.
An additive allowance of sixteen symbols per menu bit leaves the
quadratic rejection bound unchanged in form.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split

namespace Frame

variable {w : Word} {i l : Name d} {a' : Position d} {R : Finset (Name d)}
  {h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {N : MultiTapeNTM k Bool Q}

variable {I : Type*} [Fintype I] {L : I → Set Word} {f : Word → Bool} {E : Finset Word}

def FastNo (F : Set Word) (m b : ℕ) :=
  ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (N : MultiTapeNTM k Bool Q) (T S : ℕ),
    Paths.Supports N Fᶜ m T S ∧ costBits k Q T S*T ≤ b

def Budget (F : Set Word) (m b : ℕ) := Cheap F m b ∨ FastNo F m b

structure Scene (m d p : ℕ) : Prop where
  wide : 2 ≤ d
  placed : 80 + span d p = m
  short : p ≤ 15
  dense : m ≤ 16*d+283

theorem every_length (hm : 315 ≤ m) : ∃ d p, Scene m d p := by
  obtain ⟨d,p,he,hp,hd⟩ := exact_length (show 203 ≤ m-80 by omega)
  exact ⟨d,p,by omega,by omega,hp,by omega⟩

theorem Scene.sizes (H : Scene m d p) (i l : Name d) :
    (entry top p i l).length = m ∧ (entry yes p i l).length = m-26 ∧
    (entry no p i l).length = m-26 := by
  have := H.placed
  obtain ⟨ht,hy,hn⟩ := block_sizes p i l
  omega

theorem Scene.small (H : Scene m d p) (B : Budget F m b) (hb : b < 8*(h*(h-1))) :
    Small F top d p h := by
  have he : top.length + span d p = m := by rw [top_size,H.placed]
  rcases B with ⟨k,Q,hQ,M,T,S,hs,hc⟩ | ⟨k,Q,hQ,N,T,S,hs,hc⟩
  · exact sparse hs he (hc.trans_lt hb)
  exact sparse_branches hs he (hc.trans_lt hb)

variable {c r : ℕ}

theorem Scene.threshold (H : Scene m d p)
    (hb : 32*b < (m-299-16*c)^2) :
    c < d ∧ b < 8*((d-c)*(d-c-1)) := by
  have hu := H.dense
  have h₁ : c < d := by
    by_contra! he
    rw [show m-299-16*c = 0 by omega] at hb
    simp at hb
  refine ⟨h₁,?_⟩
  have h₂ : (m-299-16*c)^2 ≤ 32*(8*((d-c)*(d-c-1))) := by
    calc
      _ ≤ (16*(d-c-1))^2 := Nat.pow_le_pow_left (by omega) _
      _ = 32*(8*((d-c-1)*(d-c-1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  exact Nat.lt_of_mul_lt_mul_left (hb.trans_le h₂)

theorem Scene.common (H : Scene m d p) (B : ∀ a, Budget (L a) m b)
    (hc : Fintype.card I ≤ 2^c)
    (hb : 32*b < (m-299-16*(c+r))^2) (E : Finset Word) :
    ∃ V : Finset (Name d), 2^d + 2^c ≤ 2^(d-r) + E.card + V.card ∧
      ∀ l ∈ V, ∀ f, Reports L E p l f → ∃ i, Failing f E p i l := by
  obtain ⟨hd,hb⟩ := H.threshold hb
  obtain ⟨V,_,hv,ht⟩ := Frame.common H.wide (fun a => H.small (B a) hb) E univ
  have hw := hv.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _) _)
  rw [card_univ,show Fintype.card (Name d) = 2^d by simp [Name]] at hw
  have hu : 2^c * (2^(d-(c+r))-1) + 2^c = 2^(d-r) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.two_pow_pos _),
      ← pow_add,show c+(d-(c+r)) = d-r by omega]
  refine ⟨V,by omega,?_⟩
  intro l hl g hg
  obtain ⟨i,_,hi⟩ := ht l hl g hg
  exact ⟨i,hi⟩


end Frame

end QGCT.Consistency
