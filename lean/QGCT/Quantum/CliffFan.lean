module

public import QGCT.Quantum.CliffFork

/-!
# The shortcut and the third direct exit lie on opposite arms
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {g h q u v : Fin C.size} {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ}
    {U V : Finset (Fin C.size)} {r t : Fin C.size} {F : Finset (Fin C.size)}

open scoped Classical

structure Bent (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (U V F : Finset (Fin C.size))
    (v q u g h : Fin C.size) : Prop extends D.Tip k P X Y T U V F v where
  two_users : (D.exits v).card = 2
  left : q ∈ V
  right : u ∈ V
  ne : q ≠ u
  e₁ : v ∈ D.exits q
  e₂ : v ∈ D.exits u
  hg : g ∈ U
  hh : h ∈ F
  bypass : g ∈ D.exits q
  outside : h ∈ D.exits u

lemma Tip.bend (a : D.Tip k P X Y T U V F v) (hc : (D.exits v).card = 2) :
    ∃ q u g h, D.Bent k P X Y T U V F v q u g h := by
  obtain ⟨q,hq,u,hu,ne,e₁,e₂⟩ := a.inputs_at a.last
  have hq := (a.parent hc hq e₁).1
  have hu := (a.parent hc hu e₂).1
  obtain ⟨g,hg,hg'⟩ := a.other_port hc hq hu ne e₁ e₂
  obtain ⟨h,hh,hh'⟩ := a.other_port hc hu hq ne.symm e₂ e₁
  have hn : g ≠ h := fun e => ne (a.reader_unique hu hh' (mem_inter.mp hh).1 (e ▸ hg'))
  by_cases hg₀ : g ∈ U
  · have hh₀ : h ∉ U := fun e => hn (card_le_one.mp a.shortcut _
      (mem_inter.mpr ⟨hg₀,hg⟩) _ (mem_inter.mpr ⟨e,hh⟩))
    exact ⟨_,_,_,_,a,hc,hq,hu,ne,e₁,e₂,hg₀,a.border.symm ▸ mem_sdiff.mpr ⟨hh,hh₀⟩,hg',hh'⟩
  have hf : g ∈ F := a.border.symm ▸ mem_sdiff.mpr ⟨hg,hg₀⟩
  have hh₀ : h ∈ U := by
    by_contra e
    have hf' : h ∈ F := a.border.symm ▸ mem_sdiff.mpr ⟨hh,e⟩
    exact hn (card_le_one.mp a.outside_bound _
      (a.from_earlier hq (exit_lt e₁).ne hg' hf) _
      (a.from_earlier hu (exit_lt e₂).ne hh' hf'))
  exact ⟨_,_,_,_,a,hc,hu,hq,ne.symm,e₂,e₁,hh₀,hf,hh',hg'⟩

namespace Bent

variable (a : D.Bent k P X Y T U V F v q u g h)

include a

lemma early : h ∈ F \ D.exits v :=
  a.from_earlier a.right (exit_lt a.e₂).ne a.outside a.hh

lemma cover : F = insert h (D.exits v) := by
  apply Subset.antisymm _ (insert_subset a.hh a.top)
  intro r hr
  by_cases he : r ∈ D.exits v
  · exact mem_insert_of_mem he
  exact mem_insert.mpr (Or.inl (card_le_one.mp a.outside_bound _ (mem_sdiff.mpr ⟨hr,he⟩) _ a.early))

lemma three : F.card = 3 := by rw [a.cover,card_insert_of_notMem (mem_sdiff.mp a.early).2,a.two_users]

lemma single (hr : r ∈ V) : (D.exits r ∩ V).card ≤ 1 :=
  a.single_parent a.two_users a.left a.right a.ne a.e₁ a.e₂ hr

lemma identity (_hr : r ∈ V) (ht : t ∈ F) (he : t ∈ D.exits r) : r = u ∨ r = v := by
  have h := ht
  rw [a.cover] at h
  rcases mem_insert.mp h with rfl|e
  · exact Or.inl (a.reader_unique a.right a.outside (a.fresh ht) he)
  exact Or.inr (a.reader_unique a.last e (a.fresh ht) he)

end Bent

end QGCT.Quantum.Residual.Frame
