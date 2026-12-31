module

public import QGCT.Swap.Witnesses
public import Mathlib.Combinatorics.Pigeonhole

/-!
# A six-class bound with arbitrary edited words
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
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

open PolynomialPanel
variable {m h : ℕ} {E : Finset Word} {g : Word → Bool} {answer : Bool → Bool}

def clean (S : Finset (BitString d)) (E : Finset Word) :=
  S.filter fun v => ∀ x ∈ E, ¬region v x

theorem spared (S : Finset (BitString d)) (E : Finset Word) :
    S.card ≤ (clean S E).card + E.card := by
  let bad := S \ clean S E
  have hh (v : ↥bad) : ∃ x ∈ E, region v.val x := by
    obtain ⟨hv,hn⟩ := mem_sdiff.mp v.property
    simpa [clean,hv] using hn
  choose w hw hr using hh
  have hinj : Function.Injective (fun v : ↥bad => (⟨w v,hw v⟩ : ↥E)) := by
    intro u v he
    have h : w u = w v := congrArg Subtype.val he
    exact Subtype.ext (distinct (hr u) (h.symm ▸ hr v))
  have hle := Fintype.card_le_of_injective _ hinj
  have hsub : clean S E ⊆ S := filter_subset _ _
  simp only [Fintype.card_coe,bad,card_sdiff_of_subset hsub] at hle
  omega

theorem count_any {R : Finset (BitString d)}
    (hh : ∀ v ∈ R, ∃ m : Move × Bool, Pair f v m.1 m.2) (h : 6*m + E.card < R.card) :
    ∃ (a : Move) (b : Bool) (S : Finset (BitString d)),
      m < S.card ∧ S ⊆ clean R E ∧ ∀ v ∈ S, Pair f v a b := by
  let T := clean R E
  have ht := spared R E
  have hm : 6*m < T.card := by unfold T;omega
  let _ : Nonempty Move := ⟨.lower⟩
  choose! p hp using fun v (hv : v ∈ T) => hh v (mem_filter.mp hv).1
  have hc : (univ : Finset (Move × Bool)).card = 6 := by decide
  obtain ⟨⟨a,b⟩,_,hh⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=p) (s:=T) (t:=univ) (n:=m) (fun _ _ => mem_univ _) (by rwa [hc])
  refine ⟨a,b,_,hh,filter_subset _ _,fun v hv => ?_⟩
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  simpa only [he] using hp v hv

theorem select_any {R : Finset (BitString d)} (hd' : 0 < d)
    (hh : ∀ v ∈ R, ∃ m : Move × Bool, Pair f v m.1 m.2)
    (hm : 6*(2^h-1) + E.card < R.card)
    (hg : ∀ x, x.length = length d → x ∉ E → g x = answer (f x)) :
    ∃ (a : Move) (b : Bool) (S : Finset (BitString d)),
      S.card = 2^h ∧ S ⊆ clean R E ∧ ∀ v ∈ S,
        Pair f v a b ∧ Pair g v a (answer b) := by
  obtain ⟨a,b,T,ht,hT,hp⟩ := count_any hh hm
  obtain ⟨S,hs,hs'⟩ := exists_subset_card_eq (show 2^h ≤ T.card by omega)
  refine ⟨a,b,S,hs',hs.trans hT,fun v hv => ?_⟩
  have hx (i : ℕ) (hi : lane i) : g (word v i) = answer (f (word v i)) :=
    hg _ (word_length hd' _ hi) (fun he => (mem_filter.mp (hT (hs hv))).2 _ he (in_region v i))
  have hu := hp v (hs hv)
  exact ⟨hu,hu.1,hu.2.1,(hx _ (lanes a).1).trans (congrArg answer hu.2.2.1),
    (hx _ (lanes a).2).trans (congrArg answer hu.2.2.2)⟩
theorem count (hd : 0 < d) (h : 6*m + E.card < (errors f d).card) :
    ∃ (a : Move) (b : Bool) (S : Finset (BitString d)),
      m < S.card ∧ S ⊆ clean (errors f d) E ∧ ∀ v ∈ S, Pair f v a b :=
  count_any (fun _ hv => pair hd hv) h

theorem select (hk : Threshold (response f) (length d) k) (hd : k+2*r < d)
    (hm : 6*(2^h-1) + E.card < (ball d r).card)
    (hg : ∀ x, x.length = length d → x ∉ E → g x = answer (f x)) :
    ∃ (a : Move) (b : Bool) (S : Finset (BitString d)),
      S.card = 2^h ∧ S ⊆ clean (errors f d) E ∧ ∀ v ∈ S,
        Pair f v a b ∧ Pair g v a (answer b) :=
  select_any (by omega) (fun _ hv => pair (by omega) hv)
    (hm.trans_le (error_bound hk hd)) hg
end QGCT.Swap
