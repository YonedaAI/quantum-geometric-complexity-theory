module

public import QGCT.Quantum.SatWeaveClauses

/-!
# The parity recurrence and the selected table entry
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

namespace Schema

variable (S : Schema)

def prefixValue (Q : S.Source) (j : S.Block) (h : Fin (S.p+1)) :=
  ∑ t : S.Slot with t.val < h.val, parity S.c (Q j t)

lemma prefix_zero (Q : S.Source) (j : S.Block) : S.prefixValue Q j 0 = false := by
  simp [prefixValue,Bool.zero_eq_false]

lemma prefix_next (Q : S.Source) (j : S.Block) (t : S.Slot) :
    S.prefixValue Q j t.succ = (S.prefixValue Q j t.castSucc ^^ parity S.c (Q j t)) := by
  have he : (univ.filter fun i : S.Slot => i.val < t.succ.val) =
      insert t (univ.filter fun i : S.Slot => i.val < t.castSucc.val) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.val_succ,Fin.val_castSucc,Fin.ext_iff]
    omega
  rw [prefixValue,he,sum_insert (by simp),add_comm,Bool.add_eq_xor]
  rfl

lemma prefix_last (Q : S.Source) (j : S.Block) :
    S.prefixValue Q j (Fin.last S.p) = S.foldValue Q j := by
  rw [prefixValue,filter_true_of_mem (fun i _ => i.isLt)]
  simp only [foldValue,parity,parityOn_eq_sum]

lemma readout {Q : S.Source} {W : S.Table} {σ : S.Name → Bool}
    (h : S.Compatible Q W σ) : σ ∘ S.finalBit = S.foldValue Q := by
  obtain ⟨hp,h₀,_,_,_,hs,_⟩ := h
  have he (j : S.Block) (t : Fin (S.p+1)) : σ (S.acc j t) = S.prefixValue Q j t := by
    induction t using Fin.induction with
    | zero => rw [h₀,prefix_zero]
    | succ t ih => rw [hs,ih,hp,prefix_next]
  exact funext fun j => (he j (Fin.last _)).trans (S.prefix_last Q j)

lemma sound {Q : S.Source} {W : S.Table} {σ : S.Name → Bool}
    (h : S.Compatible Q W σ) : S.answer Q W = true := by
  have hy := S.readout h
  obtain ⟨_,_,hl,hr,hv,_,ht⟩ := h
  let y := S.foldValue Q
  have he := ht (y ∘ S.split.left) (y ∘ S.split.right)
    (hl _ (by rw [hy])) (hr _ (by rw [hy]))
  rw [hv _ (y ∘ S.split.low) (by rw [hy])] at he
  exact he

def assign (Q : S.Source) : S.Name → Bool
  | .inl (.inl (j,t)) => S.prefixValue Q j t
  | .inl (.inr (.inl u)) => decide (S.foldValue Q ∘ S.split.left = u)
  | .inl (.inr (.inr v)) => decide (S.foldValue Q ∘ S.split.right = v)
  | .inr (false,w) => parity S.c w
  | .inr (true,w) => w (S.split.value (S.foldValue Q ∘ S.split.low))

lemma complete {Q : S.Source} {W : S.Table} (h : S.answer Q W = true) :
    S.Compatible Q W (S.assign Q) := by
  have hy : S.assign Q ∘ S.finalBit = S.foldValue Q := funext fun j => S.prefix_last Q j
  rw [Compatible,hy]
  refine ⟨fun _ => rfl,S.prefix_zero Q,?_,?_,?_,S.prefix_next Q,?_⟩
  · intro u hu; exact decide_eq_true hu
  · intro v hv; exact decide_eq_true hv
  · rintro w l rfl;rfl
  intro u v hu hv
  change decide (S.foldValue Q ∘ S.split.left = u) = true at hu
  change decide (S.foldValue Q ∘ S.split.right = v) = true at hv
  rw [← of_decide_eq_true hu,← of_decide_eq_true hv]
  exact h

theorem sat_iff (Q : S.Source) (W : S.Table) :
    (S.clauses Q W).Satisfiable ↔ S.answer Q W = true := by
  simp only [CNF.Satisfiable,clauses_eval]
  exact ⟨fun ⟨_,h⟩ => S.sound h,fun h => ⟨_,S.complete h⟩⟩

end Schema

end QGCT.Quantum.SatWeave
