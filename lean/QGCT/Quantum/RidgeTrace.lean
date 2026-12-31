module

public import QGCT.Quantum.RidgeRelay

/-!
# Following the marker operand through at most seven gates
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {x : BitString n} {g h q u v : Fin C.size}
    {p w : Wire n C.size} {b : Bool} {Y H : Finset (Fin C.size)} {T : Finset (Fin n)} {d e : ℕ}
    {U V : Finset (Fin C.size)} {X' : Finset (Fin n)} {t : Fin C.size}
    {Y' : Finset (Fin C.size)} {β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Pent.Comparator

open Quad.Comparator (coreSet Door)

variable (a : Comparator D k P X Y T b U V F β g h q u)

include a

variable {m : Fin C.size}

theorem chase (ha : D.Regular k P X' Y') (hx : D.doubles k X Y ⊆ D.doubles k X' Y')
    (hI : Immediate D P Y T b β V g h q u H) (hr : D.Pair u b (.gate h) p)
    (he : Door D T g h q u m w)
    (hm : m ∈ insert u H) (ho : m ≤ u)
    (hd : ((relays D T U q).filter (· < m)).card ≤ d)
    (hv : D.Holds (8*P) T b e (fun x => traceAt C x p = traceAt C x w))
    (hc : e+4*d ≤ 28) :
    ∃ w, D.OuterWire k X' Y' (insert u H) w ∧
      D.Holds (8*P) T b 28 (fun x => traceAt C x p = traceAt C x w) := by
  induction d generalizing m w e
  all_goals
    have hread : m ∈ D.readers w := by obtain ⟨_,_,h,_⟩ := he;exact h.right
    by_cases h : ∀ v, w = .gate v → v ∉ insert u H
    · refine ⟨w,⟨⟨_,hm,hread,(a.safe he).mass⟩,?_,?_⟩,hv.weaken (by omega)⟩
      · rintro v rfl
        exact ⟨(D.prior _ _ (feeds hread)).1,h _ rfl⟩
      rintro i rfl
      exact a.no_raw ha hx a.positive he
    push Not at h
    obtain ⟨v,rfl,hu⟩ := h
    have hl := exit_lt hread
    have h₁ := (mem_insert.mp hu).resolve_left (hl.trans_le ho).ne
    rcases a.relay hI he h₁ with hs|⟨hs,t,ht,hf⟩
    · exact (a.obstructed hr hs hv (by omega)).elim
    have hlt := (prior_count hs hl).trans_le hd
  · omega
  rename_i d ih
  exact ih ht hu (hl.trans_le ho).le (Nat.le_of_lt_succ hlt)
    ((hv.join hf).map fun _ h => h.1.trans h.2) (by omega)

lemma route (ha : D.Regular k P X' Y') (hx : D.doubles k X Y ⊆ D.doubles k X' Y')
    (hI : Immediate D P Y T b β V g h q u H) :
    ∃ p w, D.Pair u b (.gate h) p ∧
      D.OuterWire k X' Y' (insert u H) w ∧
      D.Holds (8*P) T b 28 (fun x => traceAt C x p = traceAt C x w) := by
  obtain ⟨p,hp⟩ := a.marker
  obtain ⟨w,hw,h⟩ := a.chase (w:=p) (e:=0) ha hx hI hp ⟨_,_,hp,Or.inl ⟨rfl,rfl⟩⟩
    (mem_insert_self _ _) le_rfl ((card_filter_le _ _).trans a.relay_cap)
    ⟨∅,empty_subset _,by simp,fun _ _ _ _ => rfl⟩ (by decide)
  exact ⟨_,_,hp,hw,h⟩

end Pent.Comparator

end QGCT.Quantum.Residual.Frame
