module

public import QGCT.Quantum.CrestExits

/-!
# Tracking the other operand of the surviving marker
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x z : BitString n} {g h q u v : Fin C.size}
    {p w : Wire n C.size} {b c : Bool} {Y H : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ}
    {U V : Finset (Fin C.size)} {X' : Finset (Fin n)} {t : Fin C.size}
    {Y' : Finset (Fin C.size)} {β : Fin n}

open scoped Classical

lemma Rules.pair_ne (a : D.Rules P X Y) (hg : D.Clear Y g)
    (hp : D.Pair g b p w) : p ≠ w := by
  rintro rfl
  have h : D.Holds P ∅ b 1 (fun x => sig C g x = traceAt C x p) :=
    (hp.value a ∅ b).map fun _ hh => hh.trans (merge_both _ _)
  exact a.no_alias hg (Saved.copy hp.left h (by decide))

/-- The final consumer of an operand in the packet. -/
def OuterWire (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y H : Finset (Fin C.size)) (p : Wire n C.size) :=
  (∃ g ∈ H, g ∈ D.readers p ∧ g ∈ D.mass) ∧
  (∀ q, p = .gate q → q ∈ D.live ∧ q ∉ H) ∧
  (∀ i, p = .input i → i ∈ (D.active \ D.doubles k X Y) ∪ Aᶜ)

variable {F : Finset (Fin C.size)}

namespace Quad.Comparator

/-- The marker, the paid successor of the first reader, or one
of the four opposite direct readers. -/
def Door (D : Frame C A π) (T : Finset (Fin n))
    (g h q u m : Fin C.size) (p : Wire n C.size) :=
  ∃ c t, D.Pair m c t p ∧
    ((m = u ∧ t = .gate h) ∨ (m = q ∧ t = .gate g) ∨
      (∃ i ∈ T, t = .input i))

variable (a : Comparator D k P X Y T b U V F β g h q u)
variable {m : Fin C.size}

include a

lemma door (he : Door D T g h q u m p) :
    (m ∈ ({q,u} : Finset _) ∧ m ∈ D.rest k X Y \ V) ∨ m ∈ D.marks T := by
  obtain ⟨_,_,hp,he⟩ := he
  rcases he with ⟨rfl,_⟩|⟨rfl,_⟩|⟨i,hi,rfl⟩
  · exact Or.inl ⟨by simp,a.gate_out a.second a.after⟩
  · exact Or.inl ⟨by simp,a.gate_out a.first a.before⟩
  exact Or.inr (mem_biUnion.mpr ⟨_,hi,hp.left⟩)

lemma safe (he : Door D T g h q u m p) : D.Clear Y m := by
  obtain ⟨_,_,hp,he⟩ := he
  rcases he with ⟨rfl,_⟩|⟨rfl,_⟩|⟨i,hi,rfl⟩
  · exact ((safe_front (a.direct a.second)).step a.after).clear
  · exact ((safe_front (a.direct a.first)).step a.before).clear
  exact (safe_reader (mem_sdiff.mp (a.targets hi)).1 hp.left).clear

lemma no_raw (ha : D.Regular k P X' Y') (hd : D.doubles k X Y ⊆ D.doubles k X' Y')
    (hP : 1 ≤ P) (he : Door D T g h q u m (.input i)) :
    i ∈ (D.active \ D.doubles k X' Y') ∪ Aᶜ := by
  have hc := a.safe he
  obtain ⟨c,t,hp,he⟩ := he
  by_cases hx : i ∉ A
  · exact mem_union_right _ (mem_compl.mpr hx)
  have hx := not_not.mp hx
  have hi : i ∈ D.active := by
    by_contra hi
    have hf : D.FixedAt P ∅ false 1 (.input i) (D.z i) := by
      refine ⟨{i},singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hx,hi⟩),by simp [hP],?_⟩
      exact fun x _ h _ => h _ (mem_singleton_self _)
    exact a.no_alias hc (a.collapse hc.mass hp.right hf (by decide))
  refine mem_union_left _ (mem_sdiff.mpr ⟨hi,?_⟩)
  intro hi'
  have hm : m ∈ D.frontline k X' Y' := mem_biUnion.mpr ⟨_,hi',hp.right⟩
  have hf : F ⊆ D.frontline k X' Y' :=
    a.direct.trans (biUnion_subset_biUnion_of_subset_left _ hd)
  rcases he with ⟨rfl,_⟩|⟨rfl,_⟩|⟨j,hj,rfl⟩
  · exact (mem_sdiff.mp (ha.external (hf a.second) a.after)).2 hm
  · exact (mem_sdiff.mp (ha.external (hf a.first) a.before)).2 hm
  have := independent.single ha.independent hi' (hd (a.targets hj)) hp.right hp.left
  subst i
  exact a.pair_ne hc hp rfl

lemma no_data (hf : F.card = 2) (he : Door D T g h q u m (.gate v)) :
    v ∉ ({g,h} : Finset _) ∧ v ∉ U ∧ v ∉ V := by
  obtain ⟨c,t,hp,hh⟩ := show Door D T g h q u m (.gate v) from he
  have hv : m ∈ D.exits v := hp.right
  have hr : m ∉ V := by
    rcases a.door he with h|h
    · exact (mem_sdiff.mp h.2).2
    exact fun e => a.below_clear e (marked_front a.targets h)
  have hn : m ∉ F := by
    rcases a.door he with h₁|h₁
    · exact fun e => (mem_sdiff.mp (mem_sdiff.mp h₁.2).1).2 (a.direct e)
    intro e
    have he : F = {g,h} := by
      exact (eq_of_subset_of_card_le (insert_subset a.first (singleton_subset_iff.mpr a.second))
        (by rw [card_pair a.readers.ne,hf])).symm
    rw [he] at e
    rcases mem_insert.mp e with rfl|e
    · exact a.outside a.first a.color.choose_spec h₁
    exact a.initial (mem_singleton.mp e ▸ h₁)
  refine ⟨?_,fun h => hr (a.below _ h hv),fun h =>
    hn ((mem_union.mp (a.closes _ h hv)).resolve_right hr)⟩
  have hnq (hu : m = u) : t = .gate h := by
    subst m
    rcases hh with h₁|h₁|⟨i,hi,rfl⟩
    · exact h₁.2
    · exact (a.neq h₁.1.symm).elim
    exact ((mem_sdiff.mp (a.external (a.direct a.second) a.after)).2
      (mem_biUnion.mpr ⟨_,a.targets hi,hp.left⟩)).elim
  have hnu (hu : m = q) : t = .gate g := by
    subst m
    rcases hh with h₁|h₁|⟨i,hi,rfl⟩
    · exact (a.neq h₁.1).elim
    · exact h₁.2
    exact ((mem_sdiff.mp (a.external (a.direct a.first) a.before)).2
      (mem_biUnion.mpr ⟨_,a.targets hi,hp.left⟩)).elim
  intro h'
  rcases mem_insert.mp h' with rfl|h'
  · exact a.pair_ne (a.safe he) hp (hnu (mem_singleton.mp
      (show m ∈ ({q} : Finset _) from by rwa [← a.only_exit a.hβ a.readers a.before])))
  obtain rfl := mem_singleton.mp h'
  exact a.pair_ne (a.safe he) hp (hnq (mem_singleton.mp
      (show m ∈ ({u} : Finset _) from by rwa [← a.only_exit a.hβ a.readers.swap a.after])))

end Quad.Comparator

end QGCT.Quantum.Residual.Frame
