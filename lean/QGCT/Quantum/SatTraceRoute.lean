module

public import QGCT.Quantum.SatTraceNodes

/-!
# Accepting paths through arbitrary shared negation normal forms
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {N : Type} {C : NNF (Fin (width p)) N}
    {v l r : N} {z : Wire n k}

/-- An accepting descent. At OR, follow a true branch. At AND, keep one
sufficiently large child and any certificate of its sibling. Only the final
node and possible OR jumps require a bound on the shared signs. -/
inductive Route (p : Program signature n k) (C : NNF (Fin (width p)) N)
    (d m : ℕ) (x : BitString n) : N → Block n k → Prop
  | stop {v : N} {S : Block n k} (end_mass : mass (scope p C v) ≤ n-d)
      (holds : value p C v (trace p x) = true) (few : (scope p C v ∩ S).card ≤ m) :
      Route p C d m x v S
  | either {v l r : N} {S : Block n k} (big : n-d < mass (scope p C v))
      (gate : C.gate v = .or l r ∨ C.gate v = .or r l)
      (few : (scope p C v ∩ S).card ≤ m) (down : Route p C d m x l S) :
      Route p C d m x v S
  | both {v l r : N} {S T : Block n k} (gate : C.gate v = .and l r ∨ C.gate v = .and r l)
      (large : d ≤ mass (scope p C l)) (side : Suffices p C x r T)
      (down : Route p C d m x l (S ∪ T)) :
      Route p C d m x v S

lemma Route.holds (e : Route p C d m x v S) : value p C v (trace p x) = true := by
  induction e with
  | stop _ h _ => exact h
  | either _ hg _ _ ih =>
    unfold value at ih ⊢
    rcases hg with hg|hg <;> simp [NNF.eval_or hg,ih]
  | both hg _ hs _ ih =>
    have hr := hs (trace p x) (fun _ _ => rfl)
    unfold value at hr ih ⊢
    rcases hg with hg|hg <;> simp [NNF.eval_and hg,ih,hr]

/-- An OR descent can drop only signs already fixed in its context. -/
lemma drop_bound (h : Overlap p) (hn : 2 ≤ n) (he : Forces p C x l S)
    (hv : value p C l (trace p x) = true) (U : Block n k) :
    mass U ≤ mass (scope p C l) + (U ∩ S).card := by
  have hs : U ⊆ scope p C l ∪ (U ∩ S) := by
    intro w hw
    rcases mem_union.mp (he.all h hn hv w) with h|h
    · exact mem_union_right _ (mem_inter.mpr ⟨hw,h⟩)
    exact mem_union_left _ h
  exact ((mass_le hs).trans (mass_union _ _)).trans (Nat.add_le_add_left (mass_card _) _)

lemma Route.cheap (h : Overlap p) (hn : 2 ≤ n) (hd : 3*d ≤ n) (hm : m ≤ d)
    (e : Route p C d m x v S) (he : Forces p C x v S) (hb : d ≤ mass (scope p C v)) :
    Cheap p C d m x := by
  induction e with
  | @stop v S h₀ hv hf =>
    exact ⟨v,S,⟨hb,by rw [mass_compl];omega⟩,hv,he,hf⟩
  | @either v l r S h₀ hg hf h₁ ih =>
    have he' := he.next_or hg
    have := drop_bound h hn he' h₁.holds (scope p C v)
    exact ih he' (by omega)
  | both hg hl hs _ ih => exact ih (he.next_and hg hs) hl

def Correct (p : Program signature n k) (C : NNF (Fin (width p)) N) :=
  C.toFun = Prefix.sat.language.slice (width p)

lemma Correct.output (hc : Correct p C) (x : BitString n) :
    value p C C.root (trace p x) = true := by
  change C.toFun _ = _
  rw [hc]
  exact accepts_trace p x

lemma Correct.cheap (hc : Correct p C) (h : Overlap p) (hn : 2 ≤ n) (hd : 3*d ≤ n)
    (hm : m ≤ d) (e : Route p C d m x C.root ∅) : Cheap p C d m x := by
  have he : Forces p C x C.root ∅ := by
    intro s _ hs
    change C.toFun _ = true at hs
    rw [hc] at hs
    exact hs
  have hu : scope p C C.root = univ := by
    apply eq_univ_of_forall
    intro w
    simpa using he.all h hn (hc.output x) w
  refine e.cheap h hn hd hm he ?_
  rw [hu,mass,primary_univ,card_univ,Fintype.card_fin]
  omega

end QGCT.Quantum.SatTrace
