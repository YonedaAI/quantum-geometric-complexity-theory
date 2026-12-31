module

public import QGCT.Quantum.CliffTerminal
public import QGCT.Quantum.CliffInstall

/-!
# Extracting two shared labels and one expendable control
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i j : Fin n} {g h q u v : Fin C.size} {b : Bool} {Y : Finset (Fin C.size)}
    {T : Finset (Fin n)} {U V : Finset (Fin C.size)} {r s t l : Fin C.size} {α : Fin n}
    {F : Finset (Fin C.size)}

open scoped Classical

variable {E : Frame C A π} {R R' : Finset (Fin n)}
variable {J J' : Finset (Fin C.size)}

structure Trident (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (U V F : Finset (Fin C.size))
    (v : Fin C.size) (i j α : Fin n) (g h l q u r s t : Fin C.size) (b : Bool) :
    Prop extends D.Tip k P X Y T U V F v where
  top_only : F = D.exits v
  leaf : i ∈ T
  read : g ∈ U
  entry : D.Twins i g h
  bolt : D.Clear Y l
  source : D.readers (.input i) ⊆ D.exits l
  label : j ∈ D.doubles k X Y
  both : D.Twins j q u
  first : q ∈ F
  second : u ∈ F
  extra : r ∈ F
  third : r ∉ ({q,u} : Finset _)
  full_set : F = {r,q,u}
  raw : α ∈ D.selected k X Y
  fork : D.Twins α r s
  force : D.Pair r b (.input α) (.gate v)
  following : t ∈ D.exits r

theorem Six.triple (a : D.Six k P X Y T U V F)
    (hr : D.Regular k (8*P) X Y) (hk : 100 ≤ k) (hP : 1 ≤ P)
    (hex : D.ExcludesUniform k P X Y) :
    ∃ v i j α g h l q u r s t b, D.Trident k P X Y T U V F v i j α g h l q u r s t b := by
  obtain ⟨v,_,hv,he,hc⟩ := a.tip hr hk hP hex
  have hp : D.Repeated k X Y (D.exits v) := he ▸ hv.paired
  obtain ⟨j,hj,q,hq,u,hu,hju⟩ := hv.paired
  have hn : ¬F ⊆ {q,u} := fun h => by
    have := card_le_card h
    rw [hc,card_pair hju.ne] at this
    omega
  obtain ⟨r,hr',hne⟩ := not_subset.mp hn
  have hF : F = {r,q,u} := by
    exact (eq_of_subset_of_card_le (insert_subset hr' (insert_subset hq
      (singleton_subset_iff.mpr hu))) (by rw [card_insert_of_notMem hne,card_pair hju.ne,hc])).symm
  obtain ⟨α,ha,s,hs⟩ := Frame.front (a.fresh hr')
  obtain ⟨b,hb⟩ := a.two (safe_reader ha hs.first).clear.mass hs.first (he.le hr') (by simp)
  obtain ⟨t,ht⟩ := a.exit (safe_reader ha hs.first).clear
  obtain ⟨i,hi⟩ := card_pos.mp (by rw [a.size];decide : 0 < T.card)
  obtain ⟨g,hg,hi'⟩ := a.represented hi
  obtain ⟨h,hh⟩ := twins_of_double (a.targets hi) hi'
  obtain ⟨_,l,_,hl,hz⟩ := mem_filter.mp ((hv.leaves_clear hp).1 hi)
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hv,he,hi,hg,hh,hl,hz,hj,hju,hq,hu,hr',hne,hF,ha,hs,hb,ht⟩

end QGCT.Quantum.Residual.Frame
