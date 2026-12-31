module

public import QGCT.Gap.DirectFixed

/-!
# Local settings that fix three forks

Choose a latest selector in a block with exactly three
early vertices. Every rejection except the two where
both remaining selectors are true fixes all three of
their carrier bits over arbitrary rejected backgrounds.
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

def Favored (l : Vertex) (p : Row) :=
  seven p = false ∧ ∃ t ∈ selectors, t ≠ l ∧ p t = false

instance (l : Vertex) (p : Row) : Decidable (Favored l p) := by
  unfold Favored
  infer_instance

theorem favored_zero (l : Vertex) : Favored l (ground 7) := by
  revert l
  decide

theorem favored_point (l i : Vertex) : Favored l (point i) := by
  revert l i
  decide

def clearAt (p : Row) (v : Vertex) : Row := fun j => p j && decide (j ≠ v)

theorem clear_only (p : Row) (v : Vertex) : Along v p (clearAt p v) := by
  intro j hj
  by_contra hn
  exact hj (by simp [clearAt,hn])

theorem seven_edge {p : Row} (hp : seven p = true) :
    ∃ i j, Edge i j ∧ p i = true ∧ p j = true := by
  simp only [seven_apply,Bool.or_eq_true,Bool.and_eq_true] at hp
  rcases hp with (⟨ha,(hb|hb)|hb⟩|⟨ha,(hb|hb)|hb⟩)|⟨ha,(hb|hb)|hb⟩
  · exact ⟨3,6,by decide,ha,hb⟩
  · exact ⟨3,1,by decide,ha,hb⟩
  · exact ⟨3,2,by decide,ha,hb⟩
  · exact ⟨4,6,by decide,ha,hb⟩
  · exact ⟨4,0,by decide,ha,hb⟩
  · exact ⟨4,2,by decide,ha,hb⟩
  · exact ⟨5,6,by decide,ha,hb⟩
  · exact ⟨5,0,by decide,ha,hb⟩
  exact ⟨5,1,by decide,ha,hb⟩

theorem probe_neighbor :
    ∀ l ∈ selectors, ∀ v ∈ selectors, ∀ t ∈ selectors, t ≠ l →
      ∃ w, Edge v w ∧ w ∉ selectors ∧ ∀ i, Edge i w → i = v ∨ i = l ∨ i = t := by decide

theorem edge_rev : ∀ i j : Vertex, Edge i j → Edge j i := by decide

theorem clear_rejected {p : Row} (hp : seven p = false) (l : Vertex) :
    seven (clearAt p l) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,j,he,hi,hj⟩ := seven_edge h
  exact Bool.eq_false_iff.mp hp (edge_on i j he p
    (Bool.and_eq_true _ _ |>.mp hi).1 (Bool.and_eq_true _ _ |>.mp hj).1)

theorem probe_rejected {p : Row} (hp : seven p = false)
    {v l t w : Vertex} (ht : p t = false) (hl : l = v ∨ p l = false)
    (hw : ∀ i, Edge i w → i = v ∨ i = l ∨ i = t) :
    seven (clearAt (raise p w) v) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,j,he,hi,hj⟩ := seven_edge h
  simp [clearAt,raise] at hi hj
  have hn (a : Vertex) (ha : (p a = true ∨ a = w) ∧ a ≠ v) (he : Edge a w) : False := by
    have hu := ha.1.resolve_right (fun h => by
      subst a
      exact (by decide : ∀ v, ¬ Edge v v) w he)
    rcases (hw a he).resolve_left ha.2 with rfl|rfl
    · exact Bool.eq_false_iff.mp (hl.resolve_left ha.2) hu
    exact Bool.eq_false_iff.mp ht hu
  have hi' := hi.1.resolve_right (fun h => hn j hj (h ▸ edge_rev _ _ he))
  have hj' := hj.1.resolve_right (fun h => hn i hi (h ▸ he))
  exact Bool.eq_false_iff.mp hp (edge_on i j he p hi' hj')

variable {C : Carriers P (readout e)} {u : I} {v w l : Vertex} {p q : Row}

theorem fixed_probe (C : Carriers P (readout e)) (ht : P.Trimmed (readout e))
    (h : seven (clearAt p v) = false) (h' : seven (raise p v) = true) (u : I) :
    Fixed e u p (C.node (e (u,v))) := by
  by_cases hp : seven p = true
  · exact fixed_live C ht (by rw [hp,h]; decide) (clear_only p v) u
  exact fixed_live C ht (by rw [h']; exact hp) (raise_only p v) u

def Latest (C : Carriers P (readout e)) (u : I) (l : Vertex) :=
  l ∈ selectors ∧ ∀ v ∈ selectors, P.rank (C.node (e (u,v))) ≤ P.rank (C.node (e (u,l)))

theorem exists_latest (C : Carriers P (readout e)) (u : I) : ∃ l, Latest C u l :=
  selectors.exists_max_image (fun v => P.rank (C.node (e (u,v)))) ⟨3,by decide⟩

theorem fixed_favored (ht : P.Used (readout e))
    (hc : earlySet C u = selectors) (hl : Latest C u l)
    (hv : v ∈ selectors) (hp : Favored l p) : Fixed e u p (C.node (e (u,v))) := by
  obtain ⟨hp,t,ht',htl,hf⟩ := hp
  obtain ⟨w,hw,hn,hm⟩ := probe_neighbor l hl.1 v hv t ht' htl
  have he := (line_iff e u u v w).mpr ⟨rfl,hw⟩
  have hlate : C.Later (e (u,v)) (e (u,w)) := by
    refine ⟨C.separate ht.toTrimmed he,le_of_not_gt ?_⟩
    intro hr
    have hw' : w ∈ earlySet C u :=
      mem_earlySet.mpr ⟨_,reverse_on he,Ne.symm (C.separate ht.toTrimmed he),hr.le⟩
    exact hn (hc ▸ hw')
  have fixed (q : Row) (hq : seven q = false) (hft : q t = false) (hf' : l = v ∨ q l = false) :
      Fixed e u q (C.node (e (u,v))) := by
    have hd := probe_rejected hq hft hf' hm
    have hg : seven (raise (raise q w) v) = true :=
      edge_on v w hw _ (by simp [raise]) (by simp [raise])
    exact (fixed_probe C ht.toTrimmed hd hg u).previous ht hlate (raise_only _ _)
  by_cases hv' : l = v
  · exact fixed p hp hf (Or.inl hv')
  have ha : C.Early (e (u,v)) := mem_earlySet.mp (hc.symm ▸ hv)
  have hb : C.Early (e (u,l)) := mem_earlySet.mp (hc.symm ▸ hl.1)
  have later : C.Later (e (u,v)) (e (u,l)) :=
    ⟨fun he => hv' (Prod.mk.inj (e.injective (hb.injective ha ht he.symm))).2,hl.2 _ hv⟩
  exact (fixed _ (clear_rejected hp l) (by simp [clearAt,hf])
    (Or.inr (by simp [clearAt]))).previous ht later (clear_only p l)

theorem local_favored (ht : P.Used (readout e)) (hc : earlySet C u = selectors)
    (hl : Latest C u l) (hp : Favored l p) :
    ∀ x ∈ localForks C u, Fixed e u p x := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  exact fixed_favored ht hc hl (hc ▸ hv) hp

end QGCT.Gap.PairTests
