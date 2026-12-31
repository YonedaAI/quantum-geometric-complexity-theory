module

public import QGCT.Gap.PairRigidLocation

/-!
# The first gate to use a selector

At equality no selector can fork. Consequently the earliest
selector is the private input of a gate whose other operand
has no dependence on any selector.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {I : Type} [Fintype I] {e : I × Vertex ≃ Fin n} {D : BitString n → Prop}
  {P : Scheme D} {x y z : Wire n} {i j : Fin n}

abbrev readout (e : I × Vertex ≃ Fin n) := combined e.toEmbedding

def core (e : I × Vertex ≃ Fin n) := univ.image (idx e)

def robustSet (e : I × Vertex ≃ Fin n) := (core e).image source

def Select (e : I × Vertex ≃ Fin n) (i : Fin n) :=
  ∃ q, 3 ≤ q.2.val ∧ idx e q = i

def Blind (e : I × Vertex ≃ Fin n) (x : Wire n) :=
  ∀ j, Select e j → ∀ s t : BitString n, (∀ l, s l ≠ t l → l = j) → x s = x t

abbrev Tight (P : Scheme D) (e : I × Vertex ≃ Fin n) :=
  P.Saturated (robustSet e) (readout e)

omit [Fintype I] in
theorem idx_injective (e : I × Vertex ≃ Fin n) : Function.Injective (idx e) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  simpa [idx] using h

@[simp] theorem core_card (e : I × Vertex ≃ Fin n) : (core e).card = Fintype.card I * 6 := by
  simp [core,card_image_of_injective _ (idx_injective e),Slot]

theorem robust_card (e : I × Vertex ≃ Fin n) :
    (robustSet e).card = Fintype.card I * 6 := by
  simp [robustSet,card_image_of_injective _ injective]

theorem mem_robust : source i ∈ robustSet e ↔ ∃ q, idx e q = i := by
  simp [robustSet,core,injective.eq_iff]

theorem robust_stable (i) (hi : source i ∈ robustSet e) : Stable (readout e) i := by
  obtain ⟨⟨j,u⟩,rfl⟩ := mem_robust.mp hi
  exact block_stable e j _ (unselected u)

theorem Select.robust (h : Select e i) : source i ∈ robustSet e := by
  obtain ⟨q,_,he⟩ := h
  exact mem_robust.mpr ⟨q,he⟩

theorem Select.privateInput (hs : Select e i) (ht : Tight P e) : source i ∉ P.forks := by
  obtain ⟨q,hq,rfl⟩ := hs
  intro hn
  obtain ⟨a,u,b,v,ha,hu,hb,hv,α,β,γ,δ,hm⟩ := masks_of_fork ht robust_stable
    (mem_robust.mpr ⟨q,rfl⟩) hn
  obtain ⟨a,rfl⟩ := mem_robust.mp ha
  obtain ⟨u,rfl⟩ := mem_robust.mp hu
  obtain ⟨b,rfl⟩ := mem_robust.mp hb
  obtain ⟨v,rfl⟩ := mem_robust.mp hv
  exact localized_masks hq hm

omit [Fintype I] in
theorem before_first (hz : z ∈ P.gates)
    (he : ∀ j, Select e j → ∀ w ∈ P.users (source j), P.rank z ≤ P.rank w)
    (hx : x ∈ P.args z) (hn : ∀ j, Select e j → x ≠ source j) : Blind e x := by
  intro j hj s t hd
  by_contra h
  have ho := changes (P:=P) hd
  have hg := (P.mem_all.mp (P.source hz hx)).resolve_left
    fun hi => hn _ hj (ho.input _ hi h)
  let T := P.gates.filter fun w => w s ≠ w t
  have hv : x ∈ T := mem_filter.mpr ⟨hg,h⟩
  obtain ⟨w,hw,hm⟩ := T.exists_min_image P.rank ⟨x,hv⟩
  obtain ⟨hg,hc⟩ := mem_filter.mp hw
  obtain ⟨y,hy,hk⟩ := ho.gate _ hg hc
  have hu := (P.mem_all.mp (P.source hg hy)).resolve_right fun hi =>
    (P.lower hg hy).not_ge (hm y (mem_filter.mpr ⟨hi,hk⟩))
  have hl := he j hj w (Net.mem_users.mpr ⟨hg,(ho.input y hu hk) ▸ hy⟩)
  exact (P.lower hz hx).not_ge (hl.trans (hm x hv))

theorem first [Nonempty I] (ht : Tight P e) :
    ∃ i z x, Select e i ∧ P.Unique (source i) z ∧ x ∈ P.args z ∧ Blind e x := by
  let T := P.gates.filter fun w => ∃ j, Select e j ∧ source j ∈ P.args w
  have hh : T.Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty I›
    let i := idx e (j,3)
    obtain ⟨w,hw,hi⟩ := ht.used.input _ (mem_base.mpr ⟨i,rfl⟩)
    exact ⟨w,mem_filter.mpr ⟨hw,i,⟨(j,3),le_rfl,rfl⟩,hi⟩⟩
  obtain ⟨z,hz,hm⟩ := T.exists_min_image P.rank hh
  obtain ⟨hg,i,hi,he⟩ := mem_filter.mp hz
  have hu := Net.unique_of_not_fork (Net.mem_users.mpr ⟨hg,he⟩) (hi.privateInput ht)
  obtain ⟨x,hx,ha⟩ := Net.other_arg hg he
  have hw : x ∈ P.args z := by simp [ha]
  have hn := (ht.guarded.other hi.robust hu hw hx).1
  refine ⟨i,z,x,hi,hu,hw,before_first hg ?_ hw (fun j hj ht => hn (ht.symm ▸ hj.robust))⟩
  intro j hj w hw
  obtain ⟨hg,he⟩ := Net.mem_users.mp hw
  exact hm w (mem_filter.mpr ⟨hg,j,hj,he⟩)

end QGCT.Gap.PairTests
