module

public import QGCT.Gap.DirectCoface

/-!
# Vertices with a neighbor still to come

A carrier bit is independent of later inputs. If two inputs
share a carrier, differences of the final output induced by
changing just those two inputs force a carrier difference.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {D : BitString n → Prop} {P : Scheme D} {x y z f : Wire n} {i j : Fin n}
  {s t a b : BitString n}

variable {I : Type} {e : I × Vertex ≃ Fin n}

theorem above_before (h : P.Corridor y x) (ht : P.Trimmed f) : f ∉ h.before := by
  rcases h.segment with hg|he
  · exact fun ha => (h.lower _ ha).not_ge (ht.maximal hg)
  simp [he]

theorem distinct_on_joint (hi : Trail P i x) (hj : Trail P j x) (ht : P.Trimmed f)
    (hc : ∀ l, s l ≠ t l → l = i ∨ l = j) (hf : f s ≠ f t) : x s ≠ x t := by
  obtain ⟨c,_⟩ := hi.path
  obtain ⟨d,_⟩ := hj.path
  let T := P.all.filter (fun y => y s ≠ y t ∧ y ∉ c.before ∧ y ∉ d.before)
  obtain ⟨w,hw,hm⟩ := T.exists_min_image P.rank
    ⟨f,mem_filter.mpr ⟨ht.output,hf,above_before c ht,above_before d ht⟩⟩
  obtain ⟨hw',hn,ha,hb⟩ := mem_filter.mp hw
  suffices h : w = x by exact h ▸ hn
  rcases P.mem_all.mp hw' with he|hg
  · obtain ⟨l,rfl⟩ := mem_base.mp he
    rcases hc l hn with rfl|rfl
    · exact (mem_insert.mp c.start).resolve_right ha
    exact (mem_insert.mp d.start).resolve_right hb
  have h : ∃ v ∈ P.args w, v s ≠ v t := by
    obtain ⟨u,v,_,he,hr⟩ := P.valid _ hg
    rcases hr.dep _ _ hn with h|h
    · exact ⟨u,by simp [he],h⟩
    exact ⟨v,by simp [he],h⟩
  obtain ⟨v,hv,h⟩ := h
  by_cases hi : v ∈ c.before
  · exact (c.exit _ hi _ hg hv).resolve_right ha
  by_cases hj : v ∈ d.before
  · exact (d.exit _ hj _ hg hv).resolve_right hb
  exact ((P.lower hg hv).not_ge (hm v (mem_filter.mpr ⟨P.source hg hv,h,hi,hj⟩))).elim

def Carriers.Later (C : Carriers P f) (i j : Fin n) :=
  C.node i ≠ C.node j ∧ P.rank (C.node i) ≤ P.rank (C.node j)

def Carriers.Early (C : Carriers P f) (i : Fin n) :=
  ∃ j, f (line i j) = true ∧ C.Later i j

theorem Carriers.member (C : Carriers P f) (i : Fin n) : C.node i ∈ P.all := by
  obtain ⟨c,_⟩ := (C.path i).path
  exact c.endpoint

variable {C : Carriers P f}

theorem Carriers.Later.fork (h : C.Later i j) (ht : P.Used f) : C.node i ∈ P.forks := by
  refine (C.endAt i).resolve_right ?_
  intro he
  obtain ⟨w,hw⟩ := ht.parent (C.member j) (fun hn => h.1 (he.trans hn.symm))
  obtain ⟨hg,ha⟩ := Net.mem_users.mp hw
  have hl := (P.lower hg ha).trans_le (ht.maximal hg)
  exact hl.not_ge ((congrArg P.rank he.symm).le.trans h.2)

theorem Carriers.Early.fork (h : C.Early i) (ht : P.Used f) : C.node i ∈ P.forks := by
  obtain ⟨j,_,hl⟩ := h
  exact hl.fork ht

theorem Carriers.Later.ignores (h : C.Later i j) (ht : P.Used f) (hs : Along j s t) :
    C.node i s = C.node i t := (C.path j).ignores (h.fork ht) h.1 h.2 hs

theorem Carriers.Later.raise (h : C.Later i j) (ht : P.Used f) (s : BitString n) :
    C.node i (PairTests.raise s j) = C.node i s := (h.ignores ht (raise_only _ _)).symm

theorem Carriers.Early.cover {C : Carriers P (readout e)} (ht : P.Trimmed (readout e))
    (h : readout e (line i j) = true) : C.Early i ∨ C.Early j := by
  have hn := C.separate ht h
  rcases le_total (P.rank (C.node i)) (P.rank (C.node j)) with hl|hl
  · exact Or.inl ⟨j,h,hn,hl⟩
  exact Or.inr ⟨i,by rw [lines_reverse,h],Ne.symm hn,hl⟩

theorem Carriers.Early.point_ne {C : Carriers P (readout e)}
    (hi : C.Early i) (ht : P.Used (readout e)) :
    C.node i (point i) ≠ C.node i (ground n) := by
  obtain ⟨j,hj,hl⟩ := hi
  have ha : Along i (line i j) (point j) := by
    rw [lines_reverse,← raise_point]
    exact Along.symm (raise_only _ _)
  have hh := (C.path i).root ht.toTrimmed ha (by simp [hj,no_points])
  have he : PairTests.raise (ground n) j = point j := by
    funext u; simp [PairTests.raise,ground,point]
  rw [← raise_point,hl.raise ht,← he,hl.raise ht] at hh
  exact hh

theorem Carriers.Early.share_future {C : Carriers P (readout e)} {l : Fin n}
    (hi : C.Early i) (hj : C.Early j) (ht : P.Used (readout e))
    (he : C.node i = C.node j) (hl : C.Later i l) (hf : readout e (line i l) = true) :
    readout e (line j l) = true := by
  have hu := hi.point_ne ht
  have hv := hj.point_ne ht
  rw [← he] at hv
  have hs := other_value hu.symm hv.symm
  by_contra hn
  have hm : ∀ u, line i l u ≠ line j l u → u = i ∨ u = j := by
    intro u hu
    by_contra! hh
    exact hu (by simp [line,hh.1,hh.2])
  have hd := distinct_on_joint (C.path i) (he.symm ▸ C.path j) ht.toTrimmed hm
    (by rw [hf]; exact Ne.symm hn)
  rw [← raise_point,← raise_point,hl.raise ht,hl.raise ht] at hd
  exact hd hs
end QGCT.Gap.PairTests
