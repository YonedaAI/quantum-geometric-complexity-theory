module

public import QGCT.Cycles.SatCloudTwins

/-!
# A missing two-coordinate phase interaction forces many same-color pairs

For a pair of raw bit positions i,j, no interaction means that on
every face parallel to these axes the sign matrix has rank one. The
conclusion holds for arbitrary labels, including labels with no
complexity bound.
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

namespace Control

namespace Square

variable {x : Word} {j : Fin q}

def Independent (f : Word → Bool) (n i j : ℕ) :=
  ∀ y : Word, y.length = n →
    sign (f y) * sign (f (toggle (toggle y i) j)) =
      sign (f (toggle y j)) * sign (f (toggle y i))

theorem independent_xor {i j : ℕ}
    (h : ∀ y : Word, y.length = n →
      xor (f y) (f (toggle y i)) = xor (f (toggle y j)) (f (toggle (toggle y i) j))) :
    Independent f n i j := by
  have hh (a b c d : Bool) (he : xor a b = xor c d) : sign a * sign d = sign c * sign b := by
    cases a <;> cases b <;> cases c <;> cases d <;> first | exact absurd he (by decide) | decide
  exact fun y hy => hh _ _ _ _ (h y hy)

theorem all_defects (hb : q*(r+1) ≤ 2^b) (hn : x.length + space b r ≤ n)
    (hf : Independent f n (offset b r) (last n x)) :
    defects f b n r j x = univ := by
  refine eq_univ_of_forall fun z => mem_filter.mpr ⟨mem_univ _,?_⟩
  have he := hf _ (box_length j z x false false hb hn)
  rw [box_first n j z x false false hb,Bool.not_false,box_last j z x true false hb hn,
    box_last j z x false false hb hn,Bool.not_false] at he
  rw [delta]
  unfold readout
  rw [he,sub_self]
  decide

theorem independent_twins {M : ℕ} (hb : q*(r+1) ≤ 2^b) (hn : x.length + space b r ≤ n)
    (hj : j ∉ collisions b (r+1) q x) (hx : x ∈ sat.language)
    (hf : Independent f n (offset b r) (last n x)) (hM : 6*M < 2^r) :
    ∃ t > M, Nonempty (Twins f n b r t j x) := by
  apply many_twins hb hn hj hx
  rw [all_defects hb hn hf,card_univ]
  simpa [BitString] using hM

theorem fresh_exists (hq : x.length < scale b*q) (r : ℕ) :
    ∃ j : Fin q, j ∉ collisions b r q x := by
  by_contra! he
  have hh := collision_bound b r q x
  rw [eq_univ_of_forall he,card_univ,Fintype.card_fin] at hh
  exact hq.not_ge hh

theorem anywhere {M : ℕ} (hb : q*(r+1) ≤ 2^b) (hn : x.length + space b r ≤ n)
    (hq : x.length < scale b*q) (hx : x ∈ sat.language)
    (hf : Independent f n (offset b r) (last n x)) (hM : 6*M < 2^r) :
    ∃ j : Fin q, ∃ t > M, Nonempty (Twins f n b r t j x) := by
  obtain ⟨j,hj⟩ := fresh_exists hq (r+1)
  exact ⟨j,independent_twins hb hn hj hx hf hM⟩

theorem missing {M : ℕ} (hr : r+1 ≤ 2^b) (hn : space b r ≤ n)
    (hf : Independent f n (offset b r) (n-4)) (hM : 6*M < 2^r) :
    ∃ t > M, Nonempty (Twins f n b r t (0 : Fin 1) []) := by
  apply independent_twins (by simpa) (by simpa) _ _ hf hM
  · simp [collisions,parse,frames_nil,CNF.vars]
  exact (semantics _).mpr ⟨fun _ => false,by rw [parse,frames_nil];rfl⟩

end Square

end Control

end Suffix

end CloudGeometry

end QGCT.Cycles
