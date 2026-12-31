module

public import QGCT.Consistency.Ordered

/-!
# Propagation along one prescribed clause order

A wrong answer on a regular input admits a failed transition that
has the same answer and error direction as the input. It suffices
to assume correctness at the binary boundary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open UniformDiagonalization

namespace Width

variable {f : Word → Bool} {u v w : Term} {s t : Formula}

def Breach (F : Set Word) (n : ℕ) (x y z : Word) :=
  Step n x y z ∧ ¬(x ∈ F ↔ y ∈ F ∨ z ∈ F)

theorem Breach.detect (hb : Breach F n x y z) : Fails F x y z :=
  Or.inr ⟨hb.1.genuine.1,hb.2⟩

theorem Breach.executable (hb : Breach {w | f w = true} n x y z) :
    conflict x y z (f x) (f y) (f z) = true :=
  (conflict_iff f _ _ _).mpr hb.detect

theorem three {C : Clause ℕ} (hc : C.length = 3) : ∃ u v w : Term, C = [u,v,w] := by
  match C with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hc
  | [u,v,w] => exact ⟨u,v,w,rfl⟩

theorem Pair.next (hp : Pair n x) (hn : ¬ Binary x) : ∃ y z, Step n x y z := by
  obtain ⟨s,t,hs,ht,rfl⟩ := hp
  match t with
  | [] =>
    exfalso
    apply hn
    unfold Binary
    rw [decode,List.append_nil]
    exact fun _ hc => (hs _ hc).1.le
  | C::t =>
    obtain ⟨u,v,w,rfl⟩ := three (ht _ List.mem_cons_self).1
    exact ⟨_,_,s,t,u,v,w,hs,ht,rfl,rfl,rfl⟩

theorem Pair.breach {x : Word} (hp : Pair n x) (hc : Calibrated F) (he : ¬ Right F x) :
    ∃ a b c, Breach F n a b c ∧ ¬ Right F a ∧ (a ∈ F ↔ x ∈ F) ∧ a.Sublist x := by
  obtain ⟨y,z,hs⟩ := hp.next (fun h => he (hc x h))
  by_cases hm : x ∈ F ↔ y ∈ F ∨ z ∈ F
  · have hl := hs.genuine.1
    have hd : (¬ Right F y ∧ (y ∈ F ↔ x ∈ F)) ∨
        (¬ Right F z ∧ (z ∈ F ↔ x ∈ F)) := by
      have := hl.correct
      unfold Right at *
      tauto
    rcases hd with hy|hz
    · obtain ⟨a,b,c,hb,hr,ha,hh⟩ := hs.stages.2.1.breach hc hy.1
      exact ⟨a,b,c,hb,hr,ha.trans hy.2,hh.trans hl.1.sublist⟩
    obtain ⟨a,b,c,hb,hr,ha,hh⟩ := hs.stages.2.2.breach hc hz.1
    exact ⟨a,b,c,hb,hr,ha.trans hz.2,hh.trans hl.2.1.sublist⟩
  exact ⟨x,y,z,⟨hs,hm⟩,he,Iff.rfl,List.Sublist.refl x⟩
termination_by x.length
decreasing_by
  · exact hl.1.length
  · exact hl.2.1.length

theorem regular_error (h : φ.IsExactThreeDistinct) (k : ℕ)
    (hc : Calibrated F) (he : ¬Right F (encCNF (raised k φ))) :
    ∃ n > k, ∃ x y z, Breach F n x y z ∧ ¬ Right F x ∧ x.Sublist (encCNF (raised k φ)) := by
  let n := magnify k φ+1
  have hp : Pair n (encCNF (raised k φ)) :=
    ⟨[],raised k φ,by simp [Regular],raised_regular k h,rfl⟩
  obtain ⟨x,y,z,hb,hr,_,hs⟩ := hp.breach hc he
  exact ⟨n,by unfold n magnify; omega,x,y,z,hb,hr,hs⟩


end Width

end QGCT.Consistency
