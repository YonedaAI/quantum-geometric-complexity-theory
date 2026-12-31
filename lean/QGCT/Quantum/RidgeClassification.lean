module

public import QGCT.Quantum.RidgeErase

/-!
# Every remaining five-leaf component has a two-reader terminal
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {h q u v : Fin C.size} {b c : Bool} {Y Z : Finset (Fin C.size)}
    {T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)} {s : Fin C.size} {τ : ℕ}

open scoped Classical

variable {d' j' : Bool}

variable {F : Finset (Fin C.size)}

namespace Bases

variable (a : D.Bases k P X Y U V q u s v b b)

include a

lemma fork_or_chain (e : D.Pent k P X Y T b U V F) (he : D.ExcludesPent k P X Y)
    (hs : D.Arm k X Y U q s d') : D.TerminalPair k X Y U V := by
  obtain ⟨_,h|h⟩ := a.before_merge hs
  · exact (a.no_sister e.test_wide h (e.arm_bit hs ▸ hs)).elim
  exact a.last_merge e he hs h

theorem terminal_pair (e : D.Pent k P X Y T b U V F) (he : D.ExcludesPent k P X Y) :
    D.TerminalPair k X Y U V := by
  rcases a.pivot with ⟨_,hs⟩|⟨_,hs⟩|⟨_,hs⟩
  · exact a.last_arm e he hs
  · exact a.fork_or_chain e he hs
  exact a.swap.fork_or_chain e he hs

end Bases

theorem Five.classify (a : D.Five k P X Y U V) (hr : D.Regular k (8*P) X Y)
    (hk : 100 ≤ k) (hP : 1 ≤ P) (he : D.ExcludesPent k P X Y) :
    D.TerminalPair k X Y U V := by
  by_contra hn
  have h : D.Fringe k P X Y (D.origins k X Y U) U V (D.boundarySet k X Y U V) :=
    ⟨a,rfl,rfl⟩
  apply hn
  rcases a.bases with ⟨q,hq,b,hb,ha⟩|⟨q,u,s,v,b,c,ha⟩
  · exact (h.rooted hr hk hP hn hq hb ha).terminal_pair he
  have := ha.root_color hr
  subst c
  exact ha.terminal_pair (h.pent ha.tint_base hr hk hP hn) he

theorem Escapes.ridge (a : D.Escapes k P X Y τ) (b : D.ClearQuads k P X Y)
    (hr : D.Regular k (8*P) X Y) (hk : 100 ≤ k) (hP : 1 ≤ P)
    (h : D.NoInterlock k X Y) (he : D.ExcludesPent k P X Y) :
    137*(D.selected k X Y).card ≤ 36*D.live.card + 101*(D.singles k X Y).card +
      36*(D.heavy k).card + 36*(D.rim k X Y τ).card + 36 := by
  simpa using a.linked (Z:=∅) b hr h (fun e _ => e.classify hr hk hP he)

end QGCT.Quantum.Residual.Frame
