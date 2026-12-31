module

public import QGCT.Swap.Counting

/-!
# Turning a swap obstruction into disjoint failures of ternary identities
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach Calibrated)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

variable {a : Move} {b : Bool} {v u : BitString d} {E : Finset Word}

def target (a : Move) (b : Bool) := if b then neg a else pos a

theorem incorrect (h : Pair f v a b) :
    ¬Right {x | f x = true} (word v (target a b)) ∧ f (word v (target a b)) = b := by
  unfold target
  split
  · rename_i he
    exact ⟨fun h' => h.2.1 (h'.mp (h.2.2.2.trans he)),h.2.2.2⟩
  rename_i he
  exact ⟨fun h' => he (h.2.2.1.symm.trans (h'.mpr h.1)),h.2.2.1⟩

structure Failure (f : Word → Bool) (v : BitString d) (a : Move) (b : Bool)
    (x y z : Word) : Prop where
  source : Anchors.LocalFault {x | f x = true} (size d)
    (header v (target a b)) (word v (target a b)) x y z
  value : f x = b
  contrary : f x ≠ (f y || f z)
  detected : conflict x y z (f x) (f y) (f z) = true
  adjacent : Adjacent (delta (size d)) x y z

theorem failure (hd : 0 < d) (h : Pair f v a b) (hc : Calibrated {x | f x = true}) :
    ∃ x y z, Failure f v a b x y z := by
  obtain ⟨hw,hu⟩ := incorrect h
  have hi : lane (target a b) := by unfold target;split;exact (lanes a).2;exact (lanes a).1
  rw [word,split] at hw
  obtain ⟨x,y,z,hz⟩ := Anchors.ordered_prefix hc (header v (target a b)) [] (links d)
    (by rw [List.append_nil];exact header_regular hd hi v) (links_regular d)
    (by simpa using hw)
  rw [List.append_nil,← split,← word] at hz
  exact ⟨x,y,z,hz,(Bool.eq_iff_iff.mpr hz.answer).trans hu,
    fun he => hz.breach.2 (by simp [he]),hz.breach.executable,hz.breach.1.adjacent⟩

theorem Failure.located (h : Failure f v a b x y z) {w : Word} (hw : w ∈ [x,y,z]) :
    region v w := by
  refine ⟨target a b,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact h.source.first
  · exact h.source.second
  exact h.source.third

def Faults (f : Word → Bool) (a : Move) (b : Bool) (S : Finset (BitString d)) (E : Finset Word) :=
  ∃ X Y Z : BitString d → Word,
    (∀ v ∈ S, Failure f v a b (X v) (Y v) (Z v)) ∧
    (∀ v ∈ S, ∀ w ∈ [X v,Y v,Z v], w ∉ E) ∧
    ∀ v ∈ S, ∀ u ∈ S, v ≠ u → List.Disjoint [X v,Y v,Z v] [X u,Y u,Z u]

theorem faults (hd : 0 < d) {S R : Finset (BitString d)}
    (h : ∀ v ∈ S, Pair f v a b) (hc : Calibrated {x | f x = true})
    (ht : S ⊆ clean R E) : Faults f a b S E := by
  choose! X Y Z H using fun v hv => failure hd (h v hv) hc
  refine ⟨X,Y,Z,H,?_,?_⟩
  · exact fun v hv _ ht' he => (mem_filter.mp (ht hv)).2 _ he ((H v hv).located ht')
  exact fun v hv u hu hne _ hw hw' =>
    hne (distinct ((H v hv).located hw) ((H u hu).located hw'))
end QGCT.Swap
