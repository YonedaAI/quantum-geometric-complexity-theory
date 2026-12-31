module

public import QGCT.Cycles.Residual

/-!
# Closing simultaneous routes at a single layer

The distinguished target tracks are singletons. All remaining tracks
share one class and can therefore close the unused part of a permutation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}
variable {D : Network α X} {π : Equiv.Perm X}

def cleanup (H : Set X) : Stage α X where
  key x := if h : ∃ z, z∉H then (if x∈H then x else h.choose) else x
  bit _ _ := false

theorem cleanup_fixed {H : Set X} {x y : X} (hy : y∈H)
    (he : (cleanup H).tag S x=(cleanup H).tag S y) : x=y := by
  have hh : (cleanup (α:=α) H).key x = (cleanup (α:=α) H).key y := congrArg Prod.fst he
  simp only [cleanup,ite_eq_left hy] at hh
  split at hh
  · rename_i h
    split at hh
    · exact hh
    exact (h.choose_spec (hh.symm ▸ hy)).elim
  exact hh

theorem cleanup_free {H : Set X} {x y : X} (hx : x∉H) (hy : y∉H) :
    (cleanup H).tag S x=(cleanup H).tag S y := by
  have h : ∃ z, z∉H := ⟨x,hx⟩
  simp [Stage.tag,cleanup,hx,hy,h]

def close (D : Network α X) (π : Equiv.Perm X) (a : Y → X) :=
  D++[cleanup (Set.range (π.symm ∘ a))]

@[simp] theorem close_length (D : Network α X) (π : Equiv.Perm X) (a : Y → X) :
    (close D π a).length = D.length+1 := by simp [close]

variable {u v : Equiv.Perm X} {a : Y → X}

theorem Flow.finish (h : Flow S D 1 v) (β : Equiv.Perm X)
    (he : ∀ i, v (β (a i))=π.symm (a i)) :
    Flow S (close D π a) 1 (π.symm*β.symm) := by
  apply h.append
  apply Flow.single
  intro x
  let H := Set.range (π.symm ∘ a)
  by_cases hx : v x∈H
  · obtain ⟨i,hi⟩ := hx
    have hxi := v.injective ((he i).trans hi)
    rw [← hxi,he,Equiv.Perm.mul_apply,Equiv.symm_apply_apply]
  apply cleanup_free hx
  rintro ⟨i,hi⟩
  have hy : a i=β.symm x := π.symm.injective hi
  exact hx ⟨i,(he i).symm.trans (by rw [hy,Equiv.apply_symm_apply])⟩

variable [Fintype X] [DecidableEq X]

theorem Flow.exact_close (h : Flow S D 1 v) (he : ∀ i, v (a i)=π.symm (a i))
    (K : Type*) [Field K] :
    (D.length+1)*Fintype.card X ∈ ranks K (labels (close D π a) π) S := by
  rw [← close_length D π a]
  exact (h.finish (π:=π) (a:=a) 1 he).full (fun x => by simp; rfl) K

theorem Flow.almost_close (h : Flow S D 1 v) (j : Y)
    (he : ∀ i, i≠j → v (a i)=π.symm (a i)) (K : Type*) [Field K] :
    ∃ r ∈ ranks K (labels (close D π a) π) S, r ≤ (D.length+1)*Fintype.card X+1 := by
  let t := v.symm (π.symm (a j))
  let β := Equiv.swap (a j) t
  have hb (i) : v (β (a i))=π.symm (a i) := by
    by_cases hi : a i=a j
    · rw [hi,show β (a j)=t from Equiv.swap_apply_left _ _]
      exact Equiv.apply_symm_apply _ _
    have hh := he i (fun h => hi (congrArg a h))
    have ht : a i ≠ t := by
      intro h'
      exact hi (π.symm.injective (hh.symm.trans
        ((congrArg v h').trans (Equiv.apply_symm_apply _ _))))
    rwa [show β (a i)=a i from Equiv.swap_apply_of_ne_of_ne hi ht]
  rw [← close_length D π a]
  apply (h.finish β hb).one_exchange (a j) t
  intro x
  simp [β]

theorem close_transfer {K Z : Type*} [Field K]
    (h : (D.length+1)*Fintype.card X ∈ ranks K (labels (close D π a) π) S)
    (u : X → Z → K) :
    ∃ v, Evolves S D u v ∧ ∀ i, ∃ c : K, ∀ j, u (a i) j=c*v (π.symm (a i)) j := by
  rw [← close_length D π a] at h
  obtain ⟨w,hw,hw'⟩ := equality_transfer h u
  rw [close,Evolves.append] at hw
  obtain ⟨v,hv,hc⟩ := hw
  rw [Evolves.single] at hc
  refine ⟨v,hv,fun i => ?_⟩
  obtain ⟨c,he⟩ := hw' (π.symm (a i))
  obtain ⟨d,hd⟩ := hc.singleton (π.symm (a i))
    (fun _ h' => cleanup_fixed (H:=Set.range (π.symm ∘ a)) ⟨i,rfl⟩ h')
  rw [Equiv.apply_symm_apply] at he
  exact ⟨c*d,fun j => by rw [he,hd,mul_assoc]⟩

end Switching

end QGCT.Cycles
