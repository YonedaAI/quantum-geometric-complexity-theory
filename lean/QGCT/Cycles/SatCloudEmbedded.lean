module

public import QGCT.Cycles.SatCloudPattern

/-!
# Independent variations of an arbitrary inner frame

One raw occurrence is varied. Its surrounding frames remain in place,
including an unterminated final frame and a dangling final tag.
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


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Census

namespace Interpolate
variable {x y u v : Word} {a s j : ℕ} {g h : Word → Bool}

variable {P : Word → Prop}

theorem Pattern.prefix (h : Pattern x d P) (z : Word) :
    Pattern (z ++ x) d (fun y => ∃ v : Word, v.length = x.length ∧ y = z ++ v ∧ P v) := by
  rw [← zero_add d]
  refine (fixed z).append h (fun u v _ hv hu he => ?_)
  exact ⟨_,hv,by rw [hu],he⟩

theorem Pattern.suffix (h : Pattern x d P) (z : Word) :
    Pattern (x ++ z) d (fun y => ∃ v : Word, v.length = x.length ∧ y = v ++ z ∧ P v) := by
  refine h.append (fixed z) (fun u v hu _ he hv => ?_)
  exact ⟨_,hu,by rw [hv],he⟩

theorem Pattern.delimit (h : Pattern x d P) :
    Pattern (Cslib.Encoding.delimit x) d
      (fun y => ∃ v : Word, v.length = x.length ∧ y = Cslib.Encoding.delimit v ∧ P v) := by
  refine (h.tag.suffix [false]).map ?_
  rintro _ _ ⟨_,_,rfl,v,hv,rfl,hp⟩
  exact ⟨_,hv,rfl,hp⟩

theorem Pattern.frame {x : Word} (h : Pattern u d P) (hx : u ∈ frames x) :
    Pattern x d (fun y => y=x ∨ ∃ v ∈ frames y, v ≠ u ∧ P v) := by
  have hn : x ≠ [] := fun he => by rw [he,frames_nil] at hx;contradiction
  rw [frames_of_ne_nil hn,List.mem_cons] at hx
  have hraw := raw x
  nth_rw 1 [hraw]
  rcases hx with rfl|ht
  · refine (h.tag.suffix (edge x ++ dropDelimited x)).map (fun y hy hh => ?_)
    have hy' : y ≠ [] := by
      rw [← hraw] at hy
      exact fun he => hn (List.length_eq_zero_iff.mp (by rw [← hy,he];rfl))
    obtain ⟨_,_,rfl,v,hv,rfl,hp⟩ := hh
    by_cases he : v = undelimit x
    · exact Or.inl (by rw [he];exact hraw.symm)
    have hh := combine x (dropDelimited x) v id
    exact Or.inr ⟨v,by rw [frames_of_ne_nil hy',hh.1];exact List.mem_cons_self,he,hp⟩
  have hd : dropDelimited x ≠ [] := fun he => by rw [he,frames_nil] at ht;contradiction
  have ih := Pattern.frame h (x := dropDelimited x) ht
  refine ((ih.prefix (edge x)).prefix (QGCT.First.tag (undelimit x))).map (fun y hy hh => ?_)
  have hy' : y ≠ [] := by
    rw [← hraw] at hy
    exact fun he => hn (List.length_eq_zero_iff.mp (by rw [← hy,he];rfl))
  obtain ⟨_,_,rfl,z,_,rfl,hz⟩ := hh
  rcases hz with rfl|⟨v,hv,he,hp⟩
  · exact Or.inl hraw.symm
  have hh := combine x z (undelimit x) (fun he => (hd he).elim)
  exact Or.inr ⟨v,by rw [frames_of_ne_nil hy',hh.2.1]; exact List.mem_cons_of_mem _ hv,he,hp⟩
termination_by x.length
decreasing_by exact length_dropDelimited_lt hn


end Interpolate

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
