module

public import QGCT.Quantum.CliffSix

/-!
# Internal users, shortcuts and the available retirement layers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i : Fin n} {x y : BitString n} {g h q v : Fin C.size} {c : Bool}
    {Y H : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)}
    {r t : Fin C.size} {W : Finset (Fin C.size)} {F : Finset (Fin C.size)}

open scoped Classical

namespace Six

variable (a : D.Six k P X Y T U V F)

include a

lemma next_layer (hv : v ∈ V) : D.exits v ⊆ D.perimeter k X Y V ∪ V := by
  intro g hg
  by_cases h : g ∈ D.frontline k X Y
  · exact mem_union_left _ (mem_inter.mpr ⟨h,mem_biUnion.mpr ⟨v,hv,hg⟩⟩)
  exact mem_union_right _ (a.closed _ hv _ hg (mem_sdiff.mpr ⟨live_exit hg,h⟩))

lemma lone (hv : v ∈ V) (hc : (D.exits v).card ≤ 1) :
    (D.exits v ∩ V).Nonempty := by
  by_contra hn
  have h : D.exits v ⊆ D.frontline k X Y := by
    intro g hg
    exact (mem_inter.mp ((mem_union.mp (a.next_layer hv hg)).resolve_right
      fun h => hn ⟨_,mem_inter.mpr ⟨hg,h⟩⟩)).1
  have := a.terminal_size (a.clear hv) h
  omega

lemma layers (hw : W ⊆ U ∪ V) (hh : ∀ g ∈ W, D.exits g ⊆ H ∪ W) :
    D.Layers 9 H W := by
  let A := V ∪ (U ∩ D.perimeter k X Y V)
  have ha : A.card ≤ 6 := (card_union_le _ _).trans
    (by rw [a.five];have := a.shortcut;omega)
  refine ⟨fun g => if g ∈ A then (A.filter (· < g)).card + 1 else 0,?_⟩
  intro g hg
  constructor
  · have := card_filter_le A (fun t => t < g)
    dsimp only
    split <;> omega
  intro q hq
  rcases mem_union.mp (hh _ hg hq) with h|h
  · exact Or.inl h
  have hv : q ∈ A := by
    rcases mem_union.mp (hw hg) with e|e
    · exact mem_union_left _ (a.users _ e hq)
    rcases mem_union.mp (hw h) with hu|hv
    · exact mem_union_right _ (mem_inter.mpr ⟨hu,mem_inter.mpr
        ⟨a.direct hu,mem_biUnion.mpr ⟨_,e,hq⟩⟩⟩)
    exact mem_union_left _ hv
  refine Or.inr ⟨h,?_⟩
  simp only [ite_eq_left hv]
  split
  · rename_i he
    exact Nat.succ_lt_succ (prior_count he (exit_lt hq))
  omega

lemma port_rule (hg : g ∈ D.perimeter k X Y V) :
    ∃ i ∈ D.doubles k X Y, ∃ c v, v ∈ V ∧ D.Pair g c (.input i) (.gate v) := by
  obtain ⟨i,hi,r,hr⟩ := front (mem_inter.mp hg).1
  obtain ⟨v,hv,he⟩ := mem_biUnion.mp (mem_inter.mp hg).2
  obtain ⟨c,hp⟩ := a.two (safe_front (mem_inter.mp hg).1).clear.mass hr.first he (by simp)
  exact ⟨i,double_of_twins hi hr,c,v,hv,hp⟩

lemma reader_unique (_hv : v ∈ V) (hg : g ∈ D.exits v) (hf : g ∈ D.frontline k X Y)
    (he : g ∈ D.exits q) : q = v := by
  obtain ⟨_,_,_,h⟩ := front hf
  obtain ⟨_,hp⟩ := a.two (safe_front hf).clear.mass h.first hg (by simp)
  have hq := feeds he
  simpa [hp.deps] using hq

lemma exits_bound : ∑ g ∈ V, (D.exits g).card ≤ 4 + (D.perimeter k X Y V).card := by
  let E := D.perimeter k X Y V
  have hu : Disjoint E V := disjoint_right.mpr fun _ h hf =>
    a.below_clear h (mem_inter.mp hf).1
  have hs : E ∪ V ⊆ D.live := union_subset
    (fun _ h => D.mass_live (safe_front (mem_inter.mp h).1).clear.mass)
    (a.middle.trans sdiff_subset)
  have hm (g) (hg : g ∈ V) : (D.exits g).card = (D.exits g ∩ (E ∪ V)).card := by
    rw [inter_eq_left.mpr (a.next_layer hg)]
  have h (g) (hg : g ∈ E) : (D.contacts V g).card ≤ 1 := by
    obtain ⟨i,_,c,v,_,hp⟩ := a.port_rule hg
    refine card_le_one.mpr ?_
    intro x hx y hy
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    simp [hp.deps] at h₁ h₂
    exact h₁.trans h₂.symm
  have he := a.four
  unfold edges at he
  rw [sum_congr rfl hm,D.incidence _ hs,sum_union hu,he,add_comm 4]
  exact Nat.add_le_add_right ((sum_le_sum h).trans_eq (by simp [E])) _

end Six

end QGCT.Quantum.Residual.Frame
