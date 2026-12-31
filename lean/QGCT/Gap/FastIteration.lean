module

public import QGCT.Gap.FastProducts

/-!
# Linear gate counts persist through Mycielski iteration

Produce all old support products and both lists of omissions. Every
new inside product is then one additional gate and every outside
product at most two. Only one copy of the old computation is used.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fast

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Colors Colors.Myc

variable {V : Type} {G : V → V → Prop} [Fintype V] [Nonempty V] {M : Model G V}

theorem Linear.step (h : Linear M) : Linear (model M) := by
  intro n S y hy
  have hc := h S (earlier y) (fun _ => hy _)
  have hl := parts_gates (earlier y) (S := S) (fun _ => hy _)
  have hr := parts_gates (middle y) (S := S) (fun _ => hy _)
  let A := products M (earlier y) ∪ (parts (earlier y) ∪ parts (middle y))
  have hw : Synthesis interpretation S A _ := hc.union (hl.union hr)
  let U := S ∪ A
  have hi (v : V) : inside M (earlier y) v ∈ U := Or.inr (Or.inl (Or.inl ⟨v,rfl⟩))
  have ho (v : V) : outside M (earlier y) v ∈ U := Or.inr (Or.inl (Or.inr ⟨v,rfl⟩))
  have ha : whole (earlier y) ∈ U := Or.inr (Or.inr (Or.inl (Set.mem_insert _ _)))
  have hb : whole (middle y) ∈ U := Or.inr (Or.inr (Or.inr (Set.mem_insert _ _)))
  have he (v : V) : except (middle y) v ∈ U :=
    Or.inr (Or.inr (Or.inr (Set.mem_insert_of_mem _ ⟨v,rfl⟩)))
  have hn : y none ∈ U := Or.inl (hy _)
  have hm (v : V) : middle y v ∈ U := Or.inl (hy _)
  have hp (v : Next V) : Synthesis interpretation U {inside (model M) y v} 1 := by
    rcases v with _ | (v | v)
    · rw [inside_tip]
      exact (Synthesis.of_mem hb).mono Set.Subset.rfl Set.Subset.rfl (by decide)
    · rw [show some (.inl v) = old v by rfl,inside_old]
      exact (Synthesis.of_mem (hi v)).and (Synthesis.of_mem (hm v))
    rw [show some (.inr v) = shadow v by rfl,inside_shadow]
    exact (Synthesis.of_mem hn).and (Synthesis.of_mem (hi v))
  have hq (v : Next V) : Synthesis interpretation U {outside (model M) y v} 2 := by
    rcases v with _ | (v | v)
    · rw [outside_tip]
      exact ((Synthesis.of_mem hn).and (Synthesis.of_mem ha)).mono Set.Subset.rfl
        Set.Subset.rfl (by decide)
    · rw [show some (.inl v) = old v by rfl,outside_old]
      exact ((Synthesis.of_mem hn).and (Synthesis.of_mem (ho v))).and (Synthesis.of_mem (he v))
    rw [show some (.inr v) = shadow v by rfl,outside_shadow]
    exact ((Synthesis.of_mem (ho v)).and (Synthesis.of_mem hb)).mono Set.Subset.rfl
      Set.Subset.rfl (by decide)
  apply (hw.trans ((family _ hp).union (family _ hq))).mono Set.Subset.rfl Set.Subset.rfl
  simp only [Next,Fintype.card_option,Fintype.card_sum]
  omega

theorem pair_linear : Linear pair := by
  intro n S y hy
  have hs : products pair y ⊆ S := by
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · have he : inside pair y i = y i := by
        funext x
        apply Bool.eq_iff_iff.mpr
        simp only [inside,decide_eq_true_eq]
        simp [pair]
      rw [he]
      exact hy _
    have he : outside pair y i = y (!i) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [outside,decide_eq_true_eq]
      cases i <;> simp [pair]
    rw [he]
    exact hy _
  exact (Synthesis.of_subset hs).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)

attribute [local instance] Stage.finite

theorem stage_linear (t : ℕ) : Linear (stage t).M := by
  induction t with
  | zero => exact pair_linear
  | succ t ih =>
    have : Nonempty (stage t).V := (stage t).edge_exists.nonempty
    intro n S y hy
    exact ih.step S y hy

end QGCT.Gap.Slices.Fast
