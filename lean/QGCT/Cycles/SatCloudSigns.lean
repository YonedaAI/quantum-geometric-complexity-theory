module

public import QGCT.Cycles.SatCloudCrossing

/-!
# Two fixed raw sign positions in every compact-panel direction

Apart from one common block the two words in a pair are identical.
Within that block each of the two clauses changes just one raw sign,
with the direction of each change independent of the chosen pair.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace PolynomialPanel

namespace Compact

theorem series_split {G H : Fin d → CNF ℕ} (j : Fin d)
    (he : ∀ i, i ≠ j → G i = H i)
    (hl : ∀ i, (encCNF (G i)).length = n) :
    ∃ L R : Word, L.length = j.val*n ∧
      encCNF (series G) = L ++ encCNF (G j) ++ R ∧
      encCNF (series H) = L ++ encCNF (H j) ++ R := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    have hs (A : Fin (d+1) → CNF ℕ) :
        encCNF (series A) = encCNF (A 0) ++ encCNF (series (fun i => A i.succ)) := by
      rw [← concat]
      simp [series,List.ofFn_succ]
    rw [hs,hs H]
    cases j using Fin.cases with
    | zero =>
      have hh : (fun i : Fin d => G i.succ) = (fun i : Fin d => H i.succ) :=
        funext fun i => he _ i.succ_ne_zero
      rw [hh]
      exact ⟨[],_,by simp,rfl,rfl⟩
    | succ j =>
      obtain ⟨L,R,hn,hg,hh⟩ := ih (G := fun i => G i.succ) (H := fun i => H i.succ) j
        (fun i hi => he _ (mt Fin.succ_inj.mp hi)) (fun i => hl _)
      rw [hg,hh,← he _ (Ne.symm j.succ_ne_zero)]
      refine ⟨encCNF (G 0) ++ L,R,?_,by simp,by simp⟩
      rw [List.length_append,hl,hn,Fin.val_succ,add_mul,one_mul,add_comm]

def transposition (d i : ℕ) (s b : Bool) :=
  encCNF [[(parity d i,s),(parity d (i+1),b)]]

theorem sign_edge (d i : ℕ) (s b : Bool) :
    Edge (transposition d i s b) (transposition d i s (!b)) := by
  have he : Edge [b] [!b] := ⟨[],[],b,rfl,rfl⟩
  let A := delimit (delimit (encNat (parity d i)) ++ [s])
  let B := delimit (encNat (parity d (i+1)))
  have hd : ∀ c, transposition d i s c = delimit (A ++ delimit (B ++ [c])) := by
    intro c
    simp [transposition,encCNF,A,B]
  rw [hd,hd]
  exact (((he.left B).wrap).left A).wrap

theorem step_halves (d i : ℕ) (b : Bool) :
    encCNF (step d i b) =
      transposition d i true b ++ transposition d i false (!b) :=
  concat [[(parity d i,true),(parity d (i+1),b)]]
    [[(parity d i,false),(parity d (i+1),!b)]]

theorem location (p q : ℕ) (j : Fin d) :
    ∃ m : ℕ, ∀ u : BitString d, ∃ L R : Word, L.length = m ∧
      matrixWord p q u = L ++ encCNF (step d j.val (u j)) ++ R ∧
      matrixWord p q (flip j u) = L ++ encCNF (step d j.val (!u j)) ++ R := by
  let A := encCNF (ends d ++ filler p q)
  refine ⟨A.length+j.val*scale d,fun u => ?_⟩
  obtain ⟨L,R,hn,hg,hh⟩ := series_split (G := fun i => step d i.val (u i))
    (H := fun i => step d i.val (flip j u i)) j
    (fun i hi => by simp [flip,hi]) (fun i => step_length i _)
  exact ⟨A ++ L,R,by rw [List.length_append,hn],
    by simp [A,matrixWord,links,hg],
    by simp [A,matrixWord,links,hh,show flip j u j = !u j by simp [flip]]⟩

theorem matrix_injective (d p q : ℕ) :
    Function.Injective (fun u : BitString d => matrixWord p q u) := by
  intro u v he
  have hh := congrArg cnfDecoder.decode he
  dsimp only at hh
  rw [matrix_decode,matrix_decode] at hh
  let x : BitString d := fun _ => true
  let τ := assign x u
  have hu : CNF.eval τ (links u) = true := by
    rw [constraints]
    intro i
    simp only [τ,at_parity,next]
    simp [x]
  have hv := hu
  rw [List.append_cancel_left hh] at hv
  funext i
  exact Bool.xor_right_inj.mp (((constraints τ u).mp hu i).symm.trans
    ((constraints τ v).mp hv i))


end Compact

end PolynomialPanel

end CloudGeometry

end QGCT.Cycles
