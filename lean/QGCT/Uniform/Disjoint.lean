module

public import QGCT.Uniform.Search

/-!
# An effective sequence of disjoint witnesses

The endpoint codes at a stage are strictly larger than the codes of
both endpoints at all earlier stages. Given a word we can consequently
compute its image under the associated swap by bounded inspection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Encoding Filter
open scoped Classical

namespace QGCT.Uniform.Search

def upper (r : Edge) := max (Encodable.encode r.1) (Encodable.encode r.2)

theorem upper_effective : Computable upper := by
  have h₁ : Computable (fun r : Edge => Encodable.encode r.1) := Computable.encode.comp Computable.fst
  have h₂ : Computable (fun r : Edge => Encodable.encode r.2) := Computable.encode.comp Computable.snd
  exact ((ComputablePred.nat_le h₁ h₂).decide.cond h₂ h₁).of_eq
    (fun r => by simp [upper,max_def])

def port (r : Edge) (b : Bool) : Word := if b then r.2 else r.1

theorem port_le (r : Edge) (b : Bool) : Encodable.encode (port r b) ≤ upper r := by
  cases b
  · exact le_max_left _ _
  exact le_max_right _ _

variable (f : Stage → Edge)

def threshold (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun i t => upper (f (i,t))) n

def row (n : ℕ) := f (n,threshold f n)

theorem row_effective (h : Computable f) : Computable (row f) := by
  have hs : Computable₂ (fun (_ : ℕ) (s : Stage) => upper (f s)) :=
    ((upper_effective.comp h).comp Computable.snd).to₂
  have ht : Computable (threshold f) :=
    Computable.nat_rec Computable.id (Computable.const 0) hs
  exact h.comp (Computable.id.pair ht)

variable {A B : Set Word} (h : ∀ s, valid A B s (f s))

include h in
theorem port_gt (n : ℕ) (b : Bool) : threshold f n < Encodable.encode (port (row f n) b) := by
  cases b
  · exact (h (n,threshold f n)).2.2.2.1
  exact (h (n,threshold f n)).2.2.2.2

include h in
theorem growth : StrictMono (threshold f) :=
  strictMono_nat_of_lt_succ (fun n => (port_gt f h n false).trans_le (port_le (row f n) false))

include h in
theorem embedding (hd : Disjoint A B) :
    Function.Injective (fun p : ℕ × Bool => port (row f p.1) p.2) := by
  have hl {m n : ℕ} (hm : m < n) (b c : Bool) :
      port (row f m) b ≠ port (row f n) c := by
    have he : Encodable.encode (port (row f m) b) ≤ threshold f (m+1) :=
      port_le (row f m) b
    exact fun hh => ((he.trans ((growth f h).monotone hm)).trans_lt
      (port_gt f h n c)).ne (congrArg Encodable.encode hh)
  rintro ⟨m,b⟩ ⟨n,c⟩ (he : port (row f m) b = port (row f n) c)
  rcases lt_trichotomy m n with ht|rfl|ht
  · exact False.elim (hl ht _ _ he)
  · have hn : (row f m).1 ≠ (row f m).2 :=
      fun hh => Set.disjoint_left.mp hd (h (m,threshold f m)).1
        (hh.symm ▸ (show (row f m).2 ∈ B from (h _).2.1))
    cases b <;> cases c
    · rfl
    · exact False.elim (hn he)
    · exact False.elim (hn he.symm)
    rfl
  exact False.elim (hl ht _ _ he.symm)

end QGCT.Uniform.Search

namespace QGCT.Uniform

structure Quiet where
  pair : Pairs
  quiet : ∀ S ∈ P encBits, ∀ᶠ n in atTop, agree pair S n
  left : Computable (fun j => pair (j,false))
  right : Computable (fun j => pair (j,true))
  bound : ∀ j b, j < Encodable.encode (pair (j,b))

open Search in
theorem quiet_witness {A B : Set Word} (ha : IsDecidable A encBits) (hb : IsDecidable B encBits)
    (hd : Disjoint A B) (hn : ¬ Cuts encBits A B) :
    ∃ D : Quiet, ∀ n, D.pair (n,false) ∈ A ∧ D.pair (n,true) ∈ B := by
  obtain ⟨f,hf,h⟩ := choose_edge ha hb hd hn
  let e : Pairs := ⟨_,embedding f h hd⟩
  have hq (S) (hs : S ∈ P encBits) : ∀ᶠ n in atTop, agree e S n := by
    obtain ⟨i,rfl⟩ := exhaustive hs
    filter_upwards [eventually_gt_atTop i] with n hn'
    exact (h (n,threshold f n)).2.2.1 i hn'
  refine ⟨⟨e,hq,Computable.fst.comp (row_effective _ hf),
    Computable.snd.comp (row_effective _ hf),fun j b =>
      ((growth f h).id_le j).trans_lt (port_gt f h j b)⟩,fun n => ?_⟩
  exact ⟨(h (n,threshold f n)).1,(h (n,threshold f n)).2.1⟩

end QGCT.Uniform
