module

public import QGCT.Cycles.SatCloudDegreeRange

/-!
# The residual order of a terminal alternating coefficient

Taking the top coefficient in m trailing coordinates spends m units
of order. An odd terminal count with uniformly dark neighboring
prefixes therefore forces both contributions additively.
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

namespace Census

namespace Marginal
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

variable {A : Type*} [AddCommGroup A] {g : Word → A} {φ : Bool → A}

theorem low_rev (h : Low n k g) : Low n k (fun x => g x.reverse) := by
  obtain ⟨t,F,hF,he⟩ := h
  refine ⟨_,fun i y => F i y.reverse,fun i => ?_,fun x hx => he _ (by simp [hx])⟩
  obtain ⟨S,hS,hh⟩ := hF i
  refine ⟨S.image Fin.rev,card_image_le.trans hS,fun x y hx hy ha =>
    hh _ _ (by simp [hx]) (by simp [hy]) (fun j hj => ?_)⟩
  rw [List.getElem?_reverse (by omega),List.getElem?_reverse (by omega),hx,hy]
  rw [show n-1-j.val = j.rev.val by simp [Fin.rev];omega]
  exact ha _ (mem_image_of_mem _ hj)

theorem low_front (h : Low (m+L) k g) :
    Low L (k-m) (fun P => top m (fun x => g (x ++ P))) := by
  induction m generalizing k g with
  | zero =>
    rw [zero_add] at h
    exact h
  | succ m ih =>
    rw [Nat.succ_add] at h
    rw [show k-(m+1)=k-1-m by omega]
    exact ih h.diff

def residual (m : ℕ) (g : Word → A) (P : Word) := top m (fun x => g (P ++ x.reverse))

theorem low_residual (h : Low (L+m) k g) : Low L (k-m) (residual m g) := by
  rw [Nat.add_comm] at h
  refine (low_rev (low_front (low_rev h))).congr (fun P _ => ?_)
  simp only [residual,List.reverse_append,List.reverse_reverse]

theorem total_rev (m : ℕ) (g : Word → Bool) :
    total m (fun x => g x.reverse) = total m g := by
  induction m generalizing g with
  | zero => rw [total_zero,total_zero];rfl
  | succ m ih =>
    rw [total_snoc,total_cons m g]
    simp only [List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append]
    rw [ih (fun x => g (false::x)),ih (fun x => g (true::x))]

theorem residual_odd (hf : OddFaithful φ) (hm : 1 ≤ m)
    (h : total m (fun x => f (P ++ x)) = 1) : residual m (φ ∘ f) P ≠ 0 := by
  let G := fun x : Word => f (P ++ x.reverse)
  have ht : total m G = 1 := (total_rev m (fun x => f (P ++ x))).trans h
  change top m (φ ∘ G) ≠ 0
  rw [top_embed _ _ hm]
  exact hf _ (top_odd ht)

theorem residual_constant (hm : 1 ≤ m) (v : A)
    (h : ∀ x : Word, x.length = m → g (P ++ x) = v) :
    residual m g P = 0 := by
  have he : Low m 0 (fun x => g (P ++ x.reverse)) :=
    (Low.constant m 0 v).congr (fun x hx => h _ (by simp [hx]))
  exact low_top he hm

theorem charge (hf : OddFaithful φ) (hl : Low n k (φ ∘ f)) (hm : 1 ≤ m)
    (hp : P.length+m = n) (ho : total m (fun x => f (P ++ x)) = 1)
    (hc : Unified f n c) (hh : ∀ j < d, ∃ F : BitString (j+1) → Word,
      Layout F ∧ (∀ u, (F u).length = P.length) ∧ F (on _) = P ∧
      ∀ u, u ≠ on _ → ∀ y : Word, y.length = m → F u ++ y ∉ sat.language) :
    d+m ≤ k := by
  have he := OddEnd.order (f := f) ⟨P,hp,ho⟩ hf hl
  by_contra! hn
  obtain ⟨F,hF,hs,ht,hu⟩ := hh (k-m) (by omega)
  have hi := low_residual (show Low (P.length+m) k (φ ∘ f) from hp.symm ▸ hl)
  refine residual_odd hf hm ho ?_
  rw [← ht]
  apply hi.rigid hF hs
  intro u hne
  exact residual_constant hm (φ c) (fun x hx =>
    congrArg φ (hc _ (by rw [List.length_append,hs,hx,hp]) (hu u hne x hx)))


end Marginal

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
