module

public import QGCT.Gap.DirectRoute

/-!
# Incompatible cofactors force distinct first branches

An AND cofactor and an OR cofactor on the same two inputs
cannot both pass through a single unbranched path. At the
first common vertex the controlling value of one operand
would have to avoid both values of that operand.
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

theorem Along.symm (h : Along i s t) : Along i t s := fun l hl => h l (Ne.symm hl)

theorem Trail.predecessor (h : Trail P i x) (hg : x ∈ P.gates) :
    ∃ y, Trail P i y ∧ P.Unique y x := by
  cases h with
  | start => exact (P.fresh _ hg (mem_base.mpr ⟨i,rfl⟩)).elim
  | next h e => exact ⟨_,h,e⟩

theorem Trail.primary (h : Trail P i x) (hi : x ∈ base n) : source i = x := by
  cases h with
  | start => rfl
  | next h e => exact (P.fresh _ e.gate hi).elim

theorem Trail.sibling (h : Trail P i x) (e : P.Unique x y) (hz : z ∈ P.args y)
    (hn : z ≠ x) (hs : Along i s t) : z s = z t := by
  obtain ⟨c,_⟩ := h.path
  exact by_contra fun hh => c.sibling e hz hn (changes hs) hh

theorem first_joint (hi : Trail P i x) (hj : Trail P j x) (hn : i ≠ j) :
    ∃ w u v, Trail P i u ∧ Trail P j v ∧ u ≠ v ∧ P.Unique u w ∧ P.Unique v w := by
  let T := P.all.filter (fun w => Trail P i w ∧ Trail P j w)
  obtain ⟨c,_⟩ := hi.path
  obtain ⟨w,hw,hm⟩ := T.exists_min_image P.rank
    ⟨x,mem_filter.mpr ⟨c.endpoint,hi,hj⟩⟩
  obtain ⟨hw',hu,hv⟩ := mem_filter.mp hw
  have hg := (P.mem_all.mp hw').resolve_left (fun h =>
    hn (injective ((hu.primary h).trans (hv.primary h).symm)))
  obtain ⟨u,hi,ha⟩ := hu.predecessor hg
  obtain ⟨v,hj,hb⟩ := hv.predecessor hg
  refine ⟨w,u,v,hi,hj,?_,ha,hb⟩
  rintro rfl
  exact (P.lower hg ha.edge).not_ge (hm u (mem_filter.mpr ⟨P.source hg ha.edge,hi,hj⟩))

/-- The AND context uses rows 11, 01 and 10.
The OR context uses rows 10, 00 and 01. -/
theorem incompatible {p q : BitString n} (ht : P.Trimmed f)
    (hi : Trail P i x) (hj : Trail P j x) (hn : i ≠ j)
    (hs : Along i s t) (hp : Along j s p) (ha : Along i a b) (hq : Along j b q)
    (he : s i = a i) (hst : f s ≠ f t) (hsp : f s ≠ f p)
    (hab : f a ≠ f b) (hbq : f b ≠ f q) : False := by
  obtain ⟨w,u,v,hu,hv,hd,ea,eb⟩ := first_joint hi hj hn
  have hs' := hu.inherited ea hs ((hu.next ea).root ht hs hst)
  have ha' := hu.inherited ea ha ((hu.next ea).root ht ha hab)
  have he' := hu.orient hs ha hs' ha' he
  have ht' := hv.sibling eb ea.edge hd hp
  have hb' := hv.sibling eb ea.edge hd hq
  obtain ⟨β,hβ⟩ := stops ea.gate ea.edge
  by_cases h : u s = β
  · exact (hv.next eb).root ht hp hsp (hβ _ _ h (ht'.symm.trans h))
  have hk : u b = β := other_value ha' (fun h' => h (he'.trans h'))
  exact (hv.next eb).root ht hq hbq (hβ _ _ hk (hb'.symm.trans hk))

theorem or_context : ∀ i j : Vertex, Edge i j →
    ∃ u v, Edge i u ∧ Edge j v ∧ ¬ Edge u v := by decide

theorem line_iff (e : I × Vertex ≃ Fin n) (u v : I) (i j : Vertex) :
    readout e (line (e (u,i)) (e (v,j))) = true ↔ u = v ∧ Edge i j :=
  (combined_reads _).pair _ _

theorem lines_reverse (i j : Fin n) : line i j = line j i := by
  funext a
  simp [line,or_comm]

theorem no_points (e : I × Vertex ≃ Fin n) (i : Fin n) : readout e (point i) = false := by
  obtain ⟨p,rfl⟩ := e.surjective i
  exact (combined_reads _).point _

theorem line_ne (h : readout e (line i j) = true) : i ≠ j := by
  rintro rfl
  rw [show line i i = point i by funext l; simp [line,point],no_points] at h
  contradiction

theorem other_context (h : readout e (line i j) = true) :
    ∃ s, readout e s = false ∧ readout e (raise s i) = true ∧ readout e (raise s j) = true := by
  obtain ⟨⟨l,i⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨k,j⟩,rfl⟩ := e.surjective j
  obtain ⟨rfl,hij⟩ := (line_iff _ _ _ _ _).mp h
  obtain ⟨u,v,hi,hj,hn⟩ := or_context i j hij
  refine ⟨line (e (l,u)) (e (l,v)),Bool.eq_false_iff.mpr ?_,?_,?_⟩
  · exact fun hh => hn ((line_iff _ _ _ _ _).mp hh).2
  · exact line_on ((line_iff e l l i u).mpr ⟨rfl,hi⟩) (by simp [raise]) (by simp [raise,line])
  exact line_on ((line_iff e l l j v).mpr ⟨rfl,hj⟩) (by simp [raise]) (by simp [raise,line])

theorem Carriers.separate (C : Carriers P (readout e)) (ht : P.Trimmed (readout e))
    (h : readout e (line i j) = true) : C.node i ≠ C.node j := by
  intro hn
  obtain ⟨s,hs,hi,hj⟩ := other_context h
  have ha : Along i (line i j) (point j) := by
    rw [lines_reverse,← raise_point]
    exact Along.symm (raise_only _ _)
  have hb : Along j (line i j) (point i) := by
    rw [← raise_point]
    exact Along.symm (raise_only _ _)
  exact incompatible ht (C.path i) (hn.symm ▸ C.path j) (line_ne h) ha hb
    (Along.symm (raise_only s i)) (raise_only s j) (by simp [line,raise])
    (by simp [h,no_points]) (by simp [h,no_points]) (by simp [hs,hi]) (by simp [hs,hj])
end QGCT.Gap.PairTests
