module

public import QGCT.Cycles.SatCloudNoise

/-!
# A single family of paired comparisons for every label

The choices of names and signs are independent of the label. Under
a cloud cap, all errors on positive inputs lie in the union of a fixed
set of sign columns and the address rows touched by the given input.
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

def sample (b n : ℕ) (p : Fin q × BitString r) (x : Word) :=
  trials b n p.2 p.1 x.length ++ x

def agree (f : Word → Bool) (b n q r : ℕ) (x : Word) :=
  univ.filter fun p : Fin q × BitString r => f (sample b n p x) = f (blank n)

structure Panel (f : Word → Bool) (b n m q r t : ℕ) : Prop where
  lengths : ∀ (p : Fin q × BitString r) (x : Word), x.length ≤ m → (sample b n p x).length = n
  unified : Unified f n (f (blank n))
  sound : ∀ (x : Word), x.length ≤ m → x ∉ sat.language → agree f b n q r x = univ
  bound : ∀ (x : Word), x.length ≤ m → x ∈ sat.language → t*(agree f b n q r x).card ≤ q*2^r

theorem sample_length (p : Fin q × BitString r) (x : Word) (hx : x.length ≤ m)
    (hr : q*r ≤ 2^b) (hn : m + border b r ≤ n) : (sample b n p x).length = n := by
  rw [sample,List.length_append,trials_length p.2 p.1 hr (by omega)]

theorem agreement_subset {x : Word} (hp : x ∈ sat.language) (hr : q*r ≤ 2^b)
    (hn : x.length + border b r ≤ n) :
    agree f b n q r x ⊆
      (collisions b r q x ×ˢ univ) ∪ (univ ×ˢ exceptions f n (f (blank n)) (first r)) := by
  intro p he
  by_cases hj : p.1 ∈ collisions b r q x
  · exact mem_union_left _ (mem_product.mpr ⟨hj,mem_univ _⟩)
  refine mem_union_right _ (mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩)
  intro h
  have hs := (h _ (sample_length p x le_rfl hr hn) (by
    unfold sample trials Suffix.insert
    rw [List.append_assoc]
    exact fun _ hw => force_first (block_inj ..) hw)).mp ((trials_fresh p.2 x hj).mpr hp)
  exact hs (mem_filter.mp he).2

theorem Cap.agreement {M : ℕ} (h : Cap f n M)
    (ha : r+1 ≤ 2^b) (hs : M < 2^r)
    (hr : q*r ≤ 2^b) (hm : 8*b+19 ≤ m) (hn : m + border b r ≤ n)
    {x : Word} (hx : x.length ≤ m) (hp : x ∈ sat.language) :
    (agree f b n q r x).card ≤ (collisions b r q x).card * 2^r + q*M := by
  have ht : (r+1)*(8*b+19)+24 ≤ n := by unfold border at hn;rw [add_mul,one_mul];omega
  have hc := (h.uniform_first ha ht hs).2
  refine ((card_le_card (agreement_subset hp hr (by omega : x.length + border b r ≤ n))).trans
    (card_union_le ..)).trans ?_
  simp only [card_product,card_univ,BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _

theorem Cap.panel {M : ℕ} (h : Cap f n M)
    (ha : r+1 ≤ 2^b) (hs : M < 2^r)
    (hr : q*r ≤ 2^b) (hm : 8*b+19 ≤ m) (hn : m + border b r ≤ n)
    (ht : m*(2*t) ≤ q*scale b) (hu : 2*t*M ≤ 2^r) :
    Panel f b n m q r t := by
  have hh : (r+1)*(8*b+19)+24 ≤ n := by unfold border at hn;rw [add_mul,one_mul];omega
  have hc := (h.uniform_first ha hh hs).1
  refine ⟨fun p x hx => sample_length p x hx hr hn,hc,?_,?_⟩
  · intro x hx hp
    apply eq_univ_of_forall
    intro p
    exact mem_filter.mpr ⟨mem_univ _,hc _ (sample_length p x hx hr hn)
      (mt (trials_sound p.2 p.1 x) hp)⟩
  intro x hx hp
  refine (Nat.mul_le_mul_left t (h.agreement ha hs hr hm hn hx hp)).trans ?_
  have hv := (collision_bound b r q x).trans hx
  have hj : (collisions b r q x).card * (2*t) ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (by unfold scale;positivity : 0 < scale b)
    nlinarith only [Nat.mul_le_mul_right (2*t) hv,ht]
  nlinarith only [Nat.mul_le_mul_right (2^r) hj,Nat.mul_le_mul_left q hu]

theorem forced_panel_cloud {M : ℕ}
    (ha : r+1 ≤ 2^b) (hs : M < 2^r)
    (hr : q*r ≤ 2^b) (hm : 8*b+19 ≤ m) (hn : m + border b r ≤ n)
    (ht : m*(2*t) ≤ q*scale b) (hu : 2*t*M ≤ 2^r)
    (he : ¬ Panel f b n m q r t) :
    ∃ z > M, Nonempty (Cloud f n z) := by
  by_contra hh
  have h : Cap f n M := fun z C => le_of_not_gt fun h' => hh ⟨z,h',⟨C⟩⟩
  exact he (h.panel ha hs hr hm hn ht hu)

end Suffix

end CloudGeometry

end QGCT.Cycles
