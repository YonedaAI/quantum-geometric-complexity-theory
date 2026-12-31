module

public import QGCT.Uniform.Computable
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.BitsComputable
public import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime
public import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Computable matching for an individual inseparable promise

For an individual promise the finite-atom construction is a total
computable search. This uses a clocked enumeration of P and does not
require a uniform enumeration of all promises without separators.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Encoding
open Cslib.Complexity.UniformDiagonalization
open scoped Classical

namespace QGCT.Uniform.Search

theorem choice {X Y : Type} [Primcodable X] [Primcodable Y]
    {p : X → Y → Prop} (hp : ComputablePred (Function.uncurry p))
    (h : ∀ x, ∃ y, p x y) : ∃ f : X → Y, Computable f ∧ ∀ x, p x (f x) := by
  let t (x : X) (y : Y) := bif decide (p x y) then some y else none
  have ht : Computable₂ t :=
    (hp.decide.cond (Computable.option_some_iff.mpr Computable.snd) (Computable.const none)).to₂
  let s (x : X) (n : ℕ) := (Encodable.decode n).bind (t x)
  have hs : Computable₂ s := by
    change Computable (fun z : X × ℕ => s z.1 z.2)
    exact (Computable.decode.comp Computable.snd).option_bind
      (ht.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
  have hh (x) : ∃ y, y ∈ Nat.rfindOpt (s x) := by
    obtain ⟨y,hy⟩ := h x
    exact Part.dom_iff_mem.mp (Nat.rfindOpt_dom.mpr
      ⟨Encodable.encode y,y,by simp [s,Encodable.encodek,t,hy]⟩)
  choose f hf using hh
  refine ⟨f,(Partrec.rfindOpt hs).of_eq_tot hf,fun x => ?_⟩
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec (hf x)
  obtain ⟨y,_,hy⟩ := Option.mem_bind_iff.mp hn
  by_cases hp' : p x y
  · have he : f x = y := by simpa [t,hp',eq_comm] using hy
    exact he.symm ▸ hp'
  simp [t,hp'] at hy

def base (i : ℕ) : Set Word := {w | pIndexed (i,w) = true}

theorem base_poly (i : ℕ) : base i ∈ P encBits := setOf_pIndexed_mem_P i

theorem exhaustive {S : Set Word} (hs : S ∈ P encBits) : ∃ i, base i = S := by
  obtain ⟨i,_,hi⟩ := exists_setOf_pIndexed_eq hs 0
  exact ⟨i,hi⟩

theorem uniform : Computable pIndexed :=
  isComputable_pIndexed.computable_bool (computable_encProd computable_encUnary
    (show Computable encBits from Computable.id))

theorem membership {S : Set Word} (h : IsDecidable S encBits) :
    ComputablePred (· ∈ S) := by
  obtain ⟨f,hf,he⟩ := h.exists_isComputable
  have hc := hf.computable_bool (show Computable encBits from Computable.id)
  exact (ComputablePred.eq hc (Computable.const true)).of_eq (fun x => (he x).symm)

abbrev Stage := ℕ × ℕ
abbrev Edge := Word × Word
abbrev Candidate := Stage × Edge

def coherent (z : Candidate) := Same base z.1.1 z.2.1 z.2.2

theorem coherent_effective : ComputablePred coherent := by
  let p (z : Candidate) (i : ℕ) := pIndexed (i,z.2.1) = pIndexed (i,z.2.2)
  have hp : ComputablePred (Function.uncurry p) :=
    ComputablePred.eq
      (uniform.comp (Computable.snd.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))))
      (uniform.comp (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))))
  apply (ComputablePred.forall_lt hp (Computable.fst.comp Computable.fst)).of_eq
  intro z
  simp [coherent,Same,p,base]

def valid (A B : Set Word) (s : Stage) (z : Edge) :=
  z.1 ∈ A ∧ z.2 ∈ B ∧ coherent (s,z) ∧
  s.2 < Encodable.encode z.1 ∧ s.2 < Encodable.encode z.2

theorem choose_edge {A B : Set Word} (ha : IsDecidable A encBits) (hb : IsDecidable B encBits)
    (hd : Disjoint A B) (hn : ¬ Cuts encBits A B) :
    ∃ f : Stage → Edge, Computable f ∧ ∀ s, valid A B s (f s) := by
  apply choice
  · have hl : Computable (fun z : Candidate => z.2.1) := Computable.fst.comp Computable.snd
    have hr : Computable (fun z : Candidate => z.2.2) := Computable.snd.comp Computable.snd
    have ht : Computable (fun z : Candidate => z.1.2) := Computable.snd.comp Computable.fst
    apply ForMathlib.ComputablePred.and ((membership ha).comp hl)
    apply ForMathlib.ComputablePred.and ((membership hb).comp hr)
    apply ForMathlib.ComputablePred.and coherent_effective
    exact ForMathlib.ComputablePred.and (ComputablePred.nat_lt ht (Computable.encode.comp hl))
      (ComputablePred.nat_lt ht (Computable.encode.comp hr))
  rintro ⟨n,t⟩
  obtain ⟨x,y,hx,hy,h₁,h₂,h₃⟩ := split_pair base base_poly n hd hn
    ((Set.finite_Iic t).preimage (show Set.InjOn (Encodable.encode : Word → ℕ) _ from
      Encodable.encode_injective.injOn))
  exact ⟨(x,y),h₁,h₂,h₃,lt_of_not_ge hx,lt_of_not_ge hy⟩

end QGCT.Uniform.Search
