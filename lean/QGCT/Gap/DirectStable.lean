module

public import QGCT.Gap.DirectTable

/-!
# Rigidity with two rejected rows unspecified

The robust coordinates and the earliest selector
argument survive on the favored one-block promise.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {f x y z : Wire 7} {l i j : Vertex} {D : Row → Prop} {P : Scheme D}

def oneBlock : Unit × Vertex ≃ Fin 7 :=
  ⟨Prod.snd,fun i => ((),i),by rintro ⟨⟨⟩,i⟩; rfl,fun _ => rfl⟩

theorem select_one : Select oneBlock i ↔ i ∈ selectors := select_at oneBlock () i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1300000 in
theorem stable_probes : ∀ l ∈ selectors, ∀ i j : Vertex, j ≠ 6 → i ≠ j → ∀ b : Bool,
    ∃ k : Vertex, seven (testRow i j k b true) = true ∧ Favored l (testRow i j k b false) :=
  by decide

theorem Fits.stable (h : Fits seven (Favored l) f) (hl : l ∈ selectors)
    (j : Vertex) (hj : j ≠ 6) : Stable f j := by
  intro i hi b
  obtain ⟨k,hk,hf⟩ := stable_probes l hl i j hj hi b
  have hh := h.accept _ hk
  have hd := h.reject _ hf
  refine ⟨_,_,ne_of_eq_of_ne hh (ne_of_ne_of_eq (by decide : true ≠ false) hd.symm),
    ?_,by simp [testRow,hi.symm],by simp [testRow,hi.symm]⟩
  intro u hu
  by_contra hn
  exact hu (by simp [testRow,hn])

theorem Fits.robust (h : Fits seven (Favored l) f) (hl : l ∈ selectors)
    (i) (hi : source i ∈ robustSet oneBlock) : Stable f i := by
  obtain ⟨⟨_,j⟩,rfl⟩ := mem_robust.mp hi
  exact h.stable hl _ (unselected j)

theorem Fits.all_inputs (h : Fits seven (Favored l) f) (hl : l ∈ selectors) :
    AllInputs f := by
  intro i
  obtain ⟨j,hj,hij⟩ := (by decide : ∀ i : Vertex, ∃ j : Vertex, j ≠ 6 ∧ i ≠ j) i
  obtain ⟨a,b,he,hh,_⟩ := h.stable hl j hj i hij false
  exact ⟨a,b,he,hh⟩

theorem Fits.not_base (h : Fits seven (Favored l) f) : f ∉ base 7 := by
  intro hf
  obtain ⟨i,rfl⟩ := mem_base.mp hf
  have hh := h.reject _ (favored_point l i)
  simp [source,point] at hh

abbrev OneTight (P : Scheme D) (f : Wire 7) := P.Saturated (robustSet oneBlock) f

theorem private_selector (hf : Fits seven (Favored l) f) (hl : l ∈ selectors)
    (hs : Select oneBlock i) (ht : OneTight P f) : source i ∉ P.forks := by
  obtain ⟨⟨_,i⟩,hi,rfl⟩ := hs
  intro hn
  obtain ⟨a,u,b,v,ha,hu,hb,hv,α,β,γ,δ,hm⟩ := masks_of_fork ht (hf.robust hl)
    (mem_robust.mpr ⟨_,rfl⟩) hn
  obtain ⟨⟨_,a⟩,rfl⟩ := mem_robust.mp ha
  obtain ⟨⟨_,u⟩,rfl⟩ := mem_robust.mp hu
  obtain ⟨⟨_,b⟩,rfl⟩ := mem_robust.mp hb
  obtain ⟨⟨_,v⟩,rfl⟩ := mem_robust.mp hv
  exact promise_no_selector (i:=i) (a:=a) (u:=u) (b:=b) (v:=v) hi hf hm

theorem first_promise (hf : Fits seven (Favored l) f) (hl : l ∈ selectors) (ht : OneTight P f) :
    ∃ i z x, Select oneBlock i ∧ P.Unique (source i) z ∧ x ∈ P.args z ∧ Blind oneBlock x := by
  let T := P.gates.filter fun w => ∃ j, Select oneBlock j ∧ source j ∈ P.args w
  have hh : T.Nonempty := by
    obtain ⟨w,hw,hi⟩ := ht.used.input _ (mem_base.mpr ⟨3,rfl⟩)
    exact ⟨w,mem_filter.mpr ⟨hw,3,select_one.mpr (by decide),hi⟩⟩
  obtain ⟨z,hz,hm⟩ := T.exists_min_image P.rank hh
  obtain ⟨hg,i,hi,he⟩ := mem_filter.mp hz
  have hu := Net.unique_of_not_fork (Net.mem_users.mpr ⟨hg,he⟩) (private_selector hf hl hi ht)
  obtain ⟨x,hx,ha⟩ := Net.other_arg hg he
  have hw : x ∈ P.args z := by simp [ha]
  have hn := (ht.guarded.other hi.robust hu hw hx).1
  refine ⟨i,z,x,hi,hu,hw,before_first hg ?_ hw (fun j hj ht => hn (ht.symm ▸ hj.robust))⟩
  intro j hj w hw
  obtain ⟨hg,he⟩ := Net.mem_users.mp hw
  exact hm w (mem_filter.mpr ⟨hg,j,hj,he⟩)

end QGCT.Gap.PairTests
