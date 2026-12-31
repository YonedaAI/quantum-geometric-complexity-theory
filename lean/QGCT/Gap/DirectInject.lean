module

public import QGCT.Gap.DirectFuture

/-!
# The first carrier map is injective on early inputs

If two early inputs share a carrier they have a common
future neighbor. Switching on a distinguishing neighbor
then creates three distinct rows of the response table
for that single future bit. One shared bit cannot
represent all three rows.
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

theorem no_triangle : ∀ u v w, Edge u v → Edge u w → ¬ Edge v w := by decide

theorem no_third {l : Fin n} (h : readout e (line i j) = true)
    (h' : readout e (line i l) = true) : readout e (line j l) = false := by
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective j
  obtain ⟨⟨c,l⟩,rfl⟩ := e.surjective l
  exact Bool.eq_false_iff.mpr fun hh =>
    no_triangle i j l ((line_iff _ _ _ _ _).mp h).2 ((line_iff _ _ _ _ _).mp h').2
      ((line_iff _ _ _ _ _).mp hh).2

theorem line_twins (e : I × Vertex ≃ Fin n)
    (h : ∀ l, readout e (line i l) = true → readout e (line j l) = true)
    (h' : ∀ l, readout e (line j l) = true → readout e (line i l) = true) : i = j := by
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  have hr (a b : I × Vertex) :
      readout e (line (e a) (e b)) = true ↔ linked a b := (combined_reads _).pair _ _
  exact congrArg e ((system e.toEmbedding).twins u v
    (fun w hw => (hr _ _).mp (h _ ((hr _ _).mpr hw)))
    (fun w hw => (hr _ _).mp (h' _ ((hr _ _).mpr hw))))

theorem reverse_on (h : readout e (line i j) = true) : readout e (line j i) = true := by
  rw [lines_reverse,h]

variable {C : Carriers P (readout e)}

theorem Carriers.Early.share_all (hi : C.Early i) (hj : C.Early j)
    (ht : P.Used (readout e)) (he : C.node i = C.node j)
    (l : Fin n) (h : readout e (line i l) = true) : readout e (line j l) = true := by
  obtain ⟨k,hk,hl⟩ := hi
  have hjk := Carriers.Early.share_future ⟨_,hk,hl⟩ hj ht he hl hk
  have hkl := no_third h hk
  by_contra hn
  have ha : Along i (line l i) (point l) := by
    rw [← raise_point]; exact Along.symm (raise_only _ _)
  have hu := (C.path i).root ht.toTrimmed ha (by simp [reverse_on h,no_points])
  have hb : Along j (raise (line l j) k) (line l k) := by
    intro u hu
    by_contra hd
    exact hu (by simp [raise,line,hd])
  have hc : readout e (raise (line l j) k) = true :=
    line_on hjk (by simp [raise,line]) (by simp [raise])
  have hv := (C.path j).root ht.toTrimmed hb (by simp [hc,hkl])
  rw [← he,hl.raise ht,← raise_point l k,hl.raise ht] at hv
  have hs := other_value hu.symm hv.symm
  have hm : ∀ u, line l i u ≠ line l j u → u = i ∨ u = j := by
    intro u hu
    by_contra! hh
    exact hu (by simp [line,hh.1,hh.2])
  exact distinct_on_joint (C.path i) (he.symm ▸ C.path j) ht.toTrimmed hm
    (by rw [reverse_on h,lines_reverse l j]; exact Ne.symm hn) hs

theorem Carriers.Early.injective (hi : C.Early i) (hj : C.Early j)
    (ht : P.Used (readout e)) (he : C.node i = C.node j) : i = j :=
  line_twins e (hi.share_all hj ht he) (hj.share_all hi ht he.symm)

def earlySet (C : Carriers P (readout e)) (u : I) :=
  univ.filter (fun i : Vertex => C.Early (e (u,i)))

@[simp] theorem mem_earlySet {u : I} {v : Vertex} :
    v ∈ earlySet C u ↔ C.Early (e (u,v)) := by simp [earlySet]

theorem early_cover (ht : P.Trimmed (readout e))
    (u : I) (h : (earlySet C u).card ≤ 3) : earlySet C u = selectors := by
  refine cover_small _ h ?_
  intro i hi j hj
  exact mem_earlySet.mpr ((Carriers.Early.cover (C:=C) ht
    ((line_iff _ u u i j).mpr ⟨rfl,hj⟩)).resolve_left (mt mem_earlySet.mpr hi))

theorem at_least_three (C : Carriers P (readout e)) (ht : P.Trimmed (readout e)) (u : I) :
    3 ≤ (earlySet C u).card := by
  by_contra! h
  rw [early_cover ht u h.le] at h
  exact (by decide : ¬ selectors.card < 3) h
end QGCT.Gap.PairTests
