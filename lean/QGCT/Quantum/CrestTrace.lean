module

public import QGCT.Quantum.CrestDoor

/-!
# Following positive relays to an untouched operand
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {x : BitString n} {g h q u v : Fin C.size}
    {p w : Wire n C.size} {b : Bool} {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {d e : ℕ}
    {U V L : Finset (Fin C.size)} {X' : Finset (Fin n)} {r t : Fin C.size}
    {Y' : Finset (Fin C.size)} {β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Quad.Comparator

variable (a : Comparator D k P X Y T b U V F β g h q u)

include a

variable {m : Fin C.size}

lemma relay (hv : v ∈ coreSet D T V F q) (hne : v ∉ F ∪ U ∪ V) :
    ∃ p, Door D T g h q u v p ∧
      D.Holds (8*P) T b 2 (fun x => sig C v x = traceAt C x p) := by
  rcases mem_insert.mp hv with e|hv
  · subst v
    obtain ⟨p,hp⟩ := a.successor a.hβ a.readers a.color.choose_spec a.before
    refine ⟨p,⟨_,_,hp,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    apply (Holds.join a.forced (hp.value a.grade T b)).map
    intro x e
    rw [e.2,e.1]
    simpa using merge_passes (!b) (traceAt C x p)
  have hh := (notMem_union.mp hne).1
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp ((mem_union.mp
    ((mem_union.mp hv).resolve_right (notMem_union.mp hne).2)).resolve_right (notMem_union.mp hh).1)
  obtain ⟨r,hr,p,hp⟩ := a.represented hi
  have hnr : r ≠ v := ne_of_mem_of_not_mem hr (notMem_union.mp hh).2
  obtain ⟨w,hw⟩ := a.other (mem_sdiff.mp (a.targets hi)).1 ⟨hp.left,he,hnr⟩ hp
  refine ⟨w,⟨_,_,hw,Or.inr (Or.inr ⟨i,hi,rfl⟩)⟩,?_⟩
  apply Holds.weaken (d:=1) _ (by decide)
  apply (Holds.join (D.raw (8*P) b hi) (hw.value a.grade T b)).map
  intro x e
  rw [e.2,e.1]
  simpa using merge_passes (!b) (traceAt C x w)

theorem chase (ha : D.Regular k P X' Y') (hx : D.doubles k X Y ⊆ D.doubles k X' Y')
    (hP : 1 ≤ P) (hf : F.card = 2) (he : Door D T g h q u m p)
    (hm : m ∈ insert u (coreSet D T V F q)) (ho : m ≤ u)
    (hd : ((coreSet D T V F q).filter (· < m)).card ≤ d) :
    ∃ w, D.OuterWire k X' Y' (insert u (coreSet D T V F q)) w ∧
      D.Holds (8*P) T b (2*d) (fun x => traceAt C x p = traceAt C x w) := by
  induction d generalizing m p
  all_goals
    have hread : m ∈ D.readers p := by obtain ⟨_,_,h,_⟩ := he;exact h.right
    let L := insert u (coreSet D T V F q)
    by_cases h : ∀ v, p = .gate v → v ∉ L
    · refine ⟨p,⟨⟨_,hm,hread,(a.safe he).mass⟩,?_,?_⟩,
        ∅,empty_subset _,by simp,fun _ _ _ _ => rfl⟩
      · rintro v rfl
        exact ⟨(D.prior _ _ (feeds hread)).1,h _ rfl⟩
      rintro i rfl
      exact a.no_raw ha hx hP he
    push Not at h
    obtain ⟨v,rfl,hv⟩ := h
    have hl := exit_lt hread
    have hn := (hl.trans_le ho).ne
    have hu := (mem_insert.mp hv).resolve_left hn
    have hv' : (coreSet D T V F q).filter (· < v) ⊂
        (coreSet D T V F q).filter (· < m) := by
      refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hl⟩,?_⟩
      exact fun h => (mem_filter.mp (h (mem_filter.mpr ⟨hu,hl⟩))).2.false
    have hlt := (card_lt_card hv').trans_le hd
  · omega
  rename_i d ih
  obtain ⟨hf',hu',hv'⟩ := a.no_data hf he
  have hf'' : v ∉ F := by
    have eq : F = {g,h} :=
      (eq_of_subset_of_card_le (insert_subset a.first (singleton_subset_iff.mpr a.second))
        (by rw [card_pair a.readers.ne,hf])).symm
    rwa [eq]
  obtain ⟨t,ht,hp⟩ := a.relay hu (notMem_union.mpr ⟨notMem_union.mpr ⟨hf'',hu'⟩,hv'⟩)
  obtain ⟨w,hw,hr⟩ := ih ht hv (hl.trans_le ho).le (Nat.le_of_lt_succ hlt)
  refine ⟨w,hw,?_⟩
  apply Holds.weaken (d:=2+2*d) _ (by omega)
  exact (hp.join hr).map fun _ e => e.1.trans e.2

lemma route (ha : D.Regular k P X' Y') (hx : D.doubles k X Y ⊆ D.doubles k X' Y')
    (hP : 1 ≤ P) (hf : F.card = 2) :
    ∃ p w, D.Pair u b (.gate h) p ∧
      D.OuterWire k X' Y' (insert u (coreSet D T V F q)) w ∧
      D.Holds (8*P) T b 28 (fun x => traceAt C x p = traceAt C x w) := by
  obtain ⟨_,_,hh⟩ := a.other_color
  obtain ⟨p,hp⟩ := a.successor a.hβ a.readers.swap hh a.after
  rw [Bool.not_not] at hp
  have h₁ := a.core_size
  have hc : ((coreSet D T V F q).filter (· < u)).card ≤ 14 :=
    (card_filter_le _ _).trans (by omega)
  obtain ⟨w,hw,h⟩ := a.chase (p:=p) ha hx hP hf ⟨_,_,hp,Or.inl ⟨rfl,rfl⟩⟩
    (mem_insert_self _ _) le_rfl hc
  exact ⟨_,_,hp,hw,h⟩

end Quad.Comparator

end QGCT.Quantum.Residual.Frame
