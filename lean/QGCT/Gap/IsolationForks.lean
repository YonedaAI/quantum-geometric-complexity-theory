module

public import QGCT.Gap.IsolationFirst

/-!
# Three permanently fixed branches

The distinction of open neighborhoods rules out any
shared carrier among the early inputs. Their number is
at least three independently of the exterior variables.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {e : Vertex ⊕ Fin r ≃ Fin n} {R : BitString r → Prop}
  {i j l h : Vertex} {p q : Row} {s t a b : BitString r}

variable {B : First P f e}

theorem First.Early.share_future (hi : B.Early i) (hj : B.Early j)
    (ht : P.Trimmed f) (hf : Shows e R f) (he : B.node i = B.node j)
    (hl : B.Later i l) (hg : Edge i l) : Edge j l := by
  have hu := hi.point_ne ht hf
  have hv := hj.point_ne ht hf
  have hh : B.test i = B.test j := by funext p; simp [First.test,he]
  rw [← hh] at hv
  have hs := other_value hu.symm hv.symm
  by_contra hn
  have hm : ∀ u, line i l u ≠ line j l u → u = i ∨ u = j := by
    intro u hu
    by_contra! hh
    exact hu (by simp [line,hh.1,hh.2])
  have hg' : seven (line i l) = true := hg
  have hd := First.joint ht hf he hm (by rw [hg']; exact Ne.symm hn)
  rw [← raise_point,← raise_point,hl.raise ht,hl.raise ht] at hd
  exact hd hs

theorem First.Early.share_all (hi : B.Early i) (hj : B.Early j)
    (ht : P.Trimmed f) (hf : Shows e R f) (he : B.node i = B.node j) :
    Dominates i j := by
  intro l h
  obtain ⟨k,hk,hl⟩ := hi
  have hjk := First.Early.share_future ⟨_,hk,hl⟩ hj ht hf he hl hk
  have hkl : seven (line l k) = false := Bool.eq_false_iff.mpr (no_triangle i l k h hk)
  by_contra hn
  have ha : Along i (line l i) (point l) := by
    rw [← raise_point]; exact Along.symm (raise_only _ _)
  have hi : seven (line l i) = true := edge_rev _ _ h
  have hp : seven (point l) = false := seven_unit l
  have hu := B.compare ht hf ha (by simp [hi,hp])
  have hb : Along j (raise (line l j) k) (line l k) := by
    intro u hu
    by_contra hd
    exact hu (by simp [raise,line,hd])
  have hc : seven (raise (line l j) k) = true :=
    edge_on j k hjk _ (by simp [raise,line]) (by simp [raise])
  have hv := B.compare ht hf hb (by simp [hc,hkl])
  have hh : B.test i = B.test j := by funext p; simp [First.test,he]
  rw [← hh,hl.raise ht,← raise_point l k,hl.raise ht] at hv
  have hs := other_value hu.symm hv.symm
  have hm : ∀ u, line l i u ≠ line l j u → u = i ∨ u = j := by
    intro u hu
    by_contra! hh
    exact hu (by simp [line,hh.1,hh.2])
  exact First.joint ht hf he hm (by rw [hi,lines_reverse l j]; exact Ne.symm hn) hs

theorem First.Early.unique (hi : B.Early i) (hj : B.Early j)
    (ht : P.Trimmed f) (hf : Shows e R f) (he : B.node i = B.node j) : i = j :=
  no_twins i j (hi.share_all hj ht hf he) (hj.share_all hi ht hf he.symm)

def First.early (B : First P f e) := univ.filter B.Early

@[simp] theorem mem_early : i ∈ B.early ↔ B.Early i := by simp [First.early]

theorem First.three (B : First P f e) (ht : P.Trimmed f) (hf : Shows e R f)
    (h : B.early.card ≤ 3) : B.early = selectors := by
  apply cover_small B.early h
  intro i hi j hj
  have hn := B.separate ht hf hj
  have he : P.rank (B.node j) ≤ P.rank (B.node i) :=
    le_of_not_gt (fun h => hi (mem_early.mpr ⟨j,hj,hn,h.le⟩))
  exact mem_early.mpr ⟨i,edge_rev _ _ hj,hn.symm,he⟩

theorem First.many (B : First P f e) (ht : P.Trimmed f) (hf : Shows e R f) :
    3 ≤ B.early.card := by
  by_contra! hn
  rw [B.three ht hf hn.le] at hn
  exact (by decide : ¬ selectors.card < 3) hn

def First.fixed (B : First P f e) := B.early.image B.node

theorem First.size (B : First P f e) (ht : P.Trimmed f) (hf : Shows e R f) :
    B.fixed.card = B.early.card :=
  card_image_iff.mpr (fun _ hi _ hj he => (mem_early.mp hi).unique (mem_early.mp hj) ht hf he)

theorem First.forks (B : First P f e) (ht : P.Trimmed f) : B.fixed ⊆ P.forks := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (mem_early.mp hi).fork ht

theorem First.zero (B : First P f e) (ht : P.Trimmed f) (hf : Shows e R f) :
    ∀ x ∈ B.fixed, Frozen e R (ground 7) x := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (mem_early.mp hi).frozen ht hf

end QGCT.Gap.PairTests.Isolation
