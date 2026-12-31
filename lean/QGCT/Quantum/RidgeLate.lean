module

public import QGCT.Quantum.RidgeFold

/-!
# Every user of the fold must be a trapped leaf
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q v : Fin C.size} {w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)}
    {r t l : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Fold

variable (a : D.Fold k P X Y T b U V F g h t q v)

include a

lemma rg : g ∈ F ∩ D.marks T := by simp [a.returns_at]
lemma rh : h ∈ F ∩ D.marks T := by simp [a.returns_at]
lemma rt : t ∈ F ∩ D.marks T := by simp [a.returns_at]

lemma after (hr : r ∈ F ∩ D.marks T) : r < v := by
  simp only [a.returns_at,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · exact (exit_lt a.first.left).trans (exit_lt a.second.right)
  · exact (exit_lt a.first.right).trans (exit_lt a.second.right)
  exact exit_lt a.second.left

lemma latest (hr : r ∈ Quad.extra D P Y T b V F) : r ≤ v := by
  rw [a.only] at hr
  rcases mem_insert.mp hr with rfl|e
  · exact (exit_lt a.second.right).le
  exact (mem_singleton.mp e).le

lemma last_clear : D.Safe Y 4 v :=
  (safe_front (a.fresh (mem_inter.mp a.rt).1)).step a.second.left

lemma later_marked (hr : r ∈ D.exits v) : r ∈ D.marks T := by
  have h₀ := a.gate_out (mem_inter.mp a.rt).1 a.second.left
  have hh : r ∉ V := by
    intro h
    exact a.wrong_side (mem_inter.mp a.rt).1 a.second.left (a.prior h hr)
  have hn : r ∉ F := by
    intro h
    obtain ⟨i,_,c,w,hw,hp⟩ := a.gate_rule h
    have he := feeds hr
    rw [hp.deps] at he
    have eq : v = w := by simpa using he
    exact (mem_sdiff.mp h₀).2 (eq.symm ▸ hw)
  have ht := a.sink_fixed (mem_inter.mp a.rt).1 (.inl (mem_inter.mp a.rt).2)
  have hf := a.second.force a.grade ht
  have hh' := a.grade.earn (a.last_clear.step hr).clear hr hf (by decide)
  by_contra he
  exact (exit_lt hr).not_ge (a.latest (mem_sdiff.mpr ⟨hh',notMem_union.mpr
    ⟨notMem_union.mpr ⟨he,hn⟩,hh⟩⟩))

lemma trapped : D.exits v ⊆ U := by
  intro r hr
  have hm := a.later_marked hr
  have hd := marked_front a.targets hm
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hm
  have hs := a.last_clear.step hr
  obtain ⟨c,hc⟩ := a.two hs.clear.mass hr hp (by simp)
  have ht := a.sink_fixed (mem_inter.mp a.rt).1 (.inl (mem_inter.mp a.rt).2)
  have hf := hc.constant a.grade (a.second.force a.grade ht) (D.raw (8*P) b hi)
  obtain ⟨l,hl⟩ := a.exit hs.clear
  have hh := a.grade.earn (hs.step hl).clear hl hf (by decide)
  by_contra hn
  have hu : l ∉ V := fun e =>
    ((mem_union.mp (a.prior e hl)).elim hn (fun h => a.below_clear h hd))
  exact ((exit_lt hr).trans (exit_lt hl)).not_ge
    (a.latest (a.away (mem_sdiff.mpr ⟨a.external hd hl,hu⟩) hh))

lemma leaves : 2 ≤ (D.exits v).card :=
  a.terminal_size a.last_clear.clear (a.trapped.trans a.direct)

end Fold

end QGCT.Quantum.Residual.Frame
