module

public import QGCT.Gap.FullPrograms

/-!
# Red'kin's parity theorem with exact operation counts

The classical result for AND, OR and NOT, with each gate
counted, is N. P. Red'kin, “Proof of minimality of circuits
consisting of functional elements”, Systems Theory Research
23 (1973), 85–103. See also Jukna, Boolean Function Complexity,
Table 1.2. We use the closure argument of the preceding modules
for the lower bound.

A two-bit XOR uses two AND, one OR and one NOT. Insert these
gates after the existing program and retain every previous wire.
The operation counts are certified against any cost schedule.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k : ℕ} {u v : Bit n}

theorem append (p : Program signature n k) (o : Op)
    (v : Fin (signature.Arity o) → Bit n) (hv : ∀ i, v i ∈ available interpretation p) :
    ∃ q : Program signature n (k+1), available interpretation p ⊆ available interpretation q ∧
      applyGate o v ∈ available interpretation q ∧ ∀ w, q.cost w = p.cost w + w o := by
  choose wires hw using hv
  let l : Line signature n k := ⟨o,wires⟩
  refine ⟨p.gate l,?_,?_,fun _ => rfl⟩
  · rintro _ ⟨w,rfl⟩
    cases w with
    | input i => exact ⟨.input i,rfl⟩
    | gate i => exact ⟨.gate i.castSucc,by rw [Program.wireFunction_gate,
        Program.wireFunction_gate,Program.gateFunction_gate_castSucc]⟩
  refine ⟨.gate (Fin.last k),?_⟩
  rw [Program.wireFunction_gate,Program.gateFunction_gate_last]
  change applyGate o (fun i => p.wireFunction interpretation (wires i)) = _
  rw [show (fun i => p.wireFunction interpretation (wires i)) = v from funext hw]

def pairPrice (w : Op → ℕ) := 2*w .and + w .or + w .not

theorem append_pair (p : Program signature n k)
    (hu : u ∈ available interpretation p) (hv : v ∈ available interpretation p) :
    ∃ q : Program signature n (k+4), available interpretation p ⊆ available interpretation q ∧
      (fun x => u x ^^ v x) ∈ available interpretation q ∧
      ∀ w, q.cost w = p.cost w + pairPrice w := by
  let pair := fun (a b : Bit n) (i : Fin 2) => if i.val = 0 then a else b
  have hpair : ∀ i, pair u v i ∈ available interpretation p := by
    intro i
    unfold pair
    split <;> assumption
  obtain ⟨q,hq,h₁,c₁⟩ := append p .and (pair u v) hpair
  obtain ⟨r,hr,h₂,c₂⟩ := append q .or (pair u v) (fun i => hq (hpair i))
  obtain ⟨s,hs,h₃,c₃⟩ := append r .not (fun _ => _) (fun _ => hr h₁)
  obtain ⟨t,ht,h₄,c₄⟩ := append s .and (pair _ _) (fun i => by
    unfold pair
    split
    · exact hs h₂
    exact h₃)
  have he : (fun x => u x ^^ v x) = Voting.pairBit u v := by
    funext x
    unfold Voting.pairBit
    cases u x <;> cases v x <;> rfl
  exact ⟨t,((hq.trans hr).trans hs).trans ht,by rw [he]; exact h₄,fun w => by rw [c₄,c₃,c₂,c₁,pairPrice]; omega⟩

theorem parity_plan (S : Finset (Fin n)) (hs : S.Nonempty) :
    ∃ k, ∃ p : Program signature n k, parityOn S ∈ available interpretation p ∧
      k = 4*(S.card-1) ∧ ∀ w, p.cost w = pairPrice w * (S.card-1) := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert i S hi ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨k,p,hp,hk,hc⟩ := ih hn
      have ht : primary i ∈ available interpretation p := ⟨.input i,rfl⟩
      obtain ⟨q,_,hq,hw⟩ := append_pair p ht hp
      have hp' : parityOn (insert i S) = (fun x => primary i x ^^ parityOn S x) :=
        funext (parityOn_insert hi)
      have hh := card_pos.mpr hn
      rw [hp',card_insert_of_notMem hi]
      refine ⟨_,q,hq,by omega,?_⟩
      intro w
      rw [hw,hc,← Nat.mul_succ,show (S.card - 1).succ = S.card + 1 - 1 by omega]
    rw [not_nonempty_iff_eq_empty.mp hn]
    have he : parityOn ({i} : Finset (Fin n)) = primary i := funext (parityOn_singleton i)
    refine ⟨0,.empty,?_,by simp,fun w => by simp⟩
    rw [insert_empty_eq,he]
    exact ⟨.input i,rfl⟩

theorem parity_program (hn : 0 < n) :
    ∃ p : Program signature n (4*(n-1)), parity n ∈ available interpretation p ∧
      ∀ w, p.cost w = pairPrice w * (n-1) := by
  obtain ⟨k,p,hp,hk,hc⟩ := parity_plan (univ : Finset (Fin n)) (by
    rw [← card_pos,card_univ,Fintype.card_fin]
    exact hn)
  rw [card_univ,Fintype.card_fin] at hk hc
  subst k
  exact ⟨p,hp,hc⟩

theorem parity_exact (hn : 0 < n) :
    complexity interpretation (single (parity n)) = 4*(n-1) := by
  apply le_antisymm _ (parity_lower n)
  obtain ⟨p,hp,_⟩ := parity_program hn
  rw [← optimalPrice_singleton]
  exact poolCost_le p (Set.singleton_subset_iff.mpr hp)

end QGCT.Gap.Slices.Full
