module

public import QGCT.Consistency.Dichotomy
public import QGCT.Cycles.SatCloudWidth

/-!
# A wrong output persists along ordered cuts with a protected prefix
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Anchors

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

open Consistency.Width

def Keeps (H : Formula) (x : Word) : Prop := ∃ s : Formula, x = encCNF (H ++ s)

/-- At a first failed transition the answer and the direction of the error
can be preserved from the original input, as can any given binary prefix. -/
structure LocalFault (F : Set Word) (n : ℕ) (H : Formula) (root x y z : Word) : Prop where
  breach : Breach F n x y z
  wrong : ¬ Right F x
  answer : x ∈ F ↔ root ∈ F
  reaches : x.Sublist root
  first : Keeps H x
  second : Keeps H y
  third : Keeps H z

theorem ordered_prefix (hc : Calibrated F) (H s t : Formula)
    (hs : Regular n 2 (H ++ s)) (ht : Regular n 3 t)
    (he : ¬ Right F (encCNF ((H ++ s) ++ t))) :
    ∃ x y z, LocalFault F n H (encCNF ((H ++ s) ++ t)) x y z := by
  induction t generalizing s with
  | nil =>
    exfalso
    apply he
    apply hc
    rw [Binary,decode,List.append_nil]
    exact fun _ h => (hs _ h).1.le
  | cons C t ih =>
    obtain ⟨a,b,c,rfl⟩ := three (ht _ List.mem_cons_self).1
    let X := encCNF ((H ++ s) ++ [a,b,c]::t)
    let Y := encCNF ((H ++ s) ++ [b,c]::t)
    let Z := encCNF ((H ++ s) ++ [a,c]::t)
    have step : Step n X Y Z := ⟨_,_,a,b,c,hs,ht,rfl,rfl,rfl⟩
    by_cases hh : X ∈ F ↔ Y ∈ F ∨ Z ∈ F
    · have ht' : Regular n 3 t := fun _ h => ht _ (List.mem_cons_of_mem _ h)
      obtain ⟨hy,hz⟩ := hs.snoc ht
      have err : (¬Right F Y ∧ (Y ∈ F ↔ X ∈ F)) ∨ (¬Right F Z ∧ (Z ∈ F ↔ X ∈ F)) := by
        change ¬Right F X at he
        have hx := step.genuine.1.correct
        unfold Right at *
        tauto
      have lift (D : Clause ℕ) (hD : Regular n 2 ((H ++ s) ++ [D]))
          (hr : ¬Right F (encCNF ((H ++ s) ++ D::t))) :
          ∃ x y z, LocalFault F n H (encCNF ((H ++ s) ++ D::t)) x y z := by
        simpa only [List.append_assoc,List.singleton_append] using
          ih (s ++ [D]) (by simpa only [List.append_assoc] using hD) ht'
            (by simpa only [List.append_assoc,List.singleton_append] using hr)
      rcases err with hy'|hz'
      · obtain ⟨x,y,z,h⟩ := lift _ hy hy'.1
        exact ⟨x,y,z,h.breach,h.wrong,h.answer.trans hy'.2,
          h.reaches.trans step.genuine.1.1.sublist,h.first,h.second,h.third⟩
      obtain ⟨x,y,z,h⟩ := lift _ hz hz'.1
      exact ⟨x,y,z,h.breach,h.wrong,h.answer.trans hz'.2,
        h.reaches.trans step.genuine.1.2.1.sublist,h.first,h.second,h.third⟩
    refine ⟨X,Y,Z,⟨step,hh⟩,he,Iff.rfl,List.Sublist.refl X,⟨s ++ [a,b,c]::t,?_⟩,
      ⟨s ++ [b,c]::t,?_⟩,⟨s ++ [a,c]::t,?_⟩⟩ <;>
      simp only [X,Y,Z,List.append_assoc]
end QGCT.Anchors
