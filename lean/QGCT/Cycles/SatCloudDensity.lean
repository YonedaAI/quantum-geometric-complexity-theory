module

public import QGCT.Cycles.SatCloudPaired

/-!
# The empirical frequency of equal classical bits under one fixed sign edit

A high frequency on any positive raw suffix forces a set of same-color
pairs on that very suffix. With a cap on clouds, every negative suffix
has frequency one, and the positive frequency is uniformly small.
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

namespace Control

variable {x : Word}

def mass (f : Word → Bool) (b n q r : ℕ) (x : Word) :=
  ∑ j : Fin q, (same f b n r j x).card

theorem mass_le {M : ℕ} (h : ∀ j ∉ collisions b (r+1) q x, (same f b n r j x).card ≤ M) :
    mass f b n q r x ≤ q*M + (collisions b (r+1) q x).card * 2^r := by
  let S := collisions b (r+1) q x
  have ht (j : Fin q) : (same f b n r j x).card ≤ M + (if j ∈ S then 2^r else 0) := by
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj]
      have hh := card_le_univ (same f b n r j x)
      rw [show Fintype.card (BitString r) = 2^r by simp [BitString]] at hh
      omega
    rw [ite_eq_right hj,add_zero]
    exact h _ hj
  refine (sum_le_sum (s := univ) (fun j _ => ht j)).trans ?_
  rw [sum_add_distrib,← sum_filter]
  simp [S]

theorem dense_pairs {M : ℕ} (hb : q*(r+1) ≤ 2^b) (hn : x.length + reserve b r ≤ n)
    (hx : x ∈ sat.language)
    (he : q*(2*M) + (collisions b (r+1) q x).card * 2^r < mass f b n q r x) :
    ∃ t > M, Nonempty (Pairs f n (offset b r) t x) := by
  by_contra hz
  exact he.not_ge (mass_le fun _ hj => le_of_not_gt fun hs =>
    hz (many_pairs hb hn hj hx hs))

theorem same_le {M : ℕ} {j : Fin q} (h : Cap f n M) {c : Bool} (hc : Unified f n c)
    (hb : q*(r+1) ≤ 2^b) (hn : x.length + reserve b r ≤ n)
    (hj : j ∉ collisions b (r+1) q x) (hx : x ∈ sat.language) :
    (same f b n r j x).card ≤ M := by
  by_contra! he
  have hh (z : BitString r) (hz : z ∈ same f b n r j x) :
      f (label b n j z false x) = c :=
    (mem_filter.mp hz).2.trans (hc _ (label_length j z true x hb hn) (label_no _ _ _ _ _))
  obtain ⟨P⟩ := pairs_of_signs hb hn hj hx (Subset.refl _) hh
  exact he.not_ge (h _ (P.cloud ((Nat.zero_le _).trans_lt he)))

theorem all_same {j : Fin q} {c : Bool} (hc : Unified f n c)
    (hb : q*(r+1) ≤ 2^b) (hn : x.length + reserve b r ≤ n) (hx : x ∉ sat.language) :
    same f b n r j x = univ := by
  apply eq_univ_of_forall
  intro z
  have ht : label b n j z false x ∉ sat.language :=
    fun hp => hx (trials_sound (b := b) (n := n) (mark z) j x (by
      rw [trials,insert_truth]
      exact ((ctrl_truth ..).mp hp).2))
  exact mem_filter.mpr ⟨mem_univ _,(hc _ (label_length j z false x hb hn) ht).trans
    (hc _ (label_length j z true x hb hn) (label_no _ _ _ _ _)).symm⟩

structure Profile (f : Word → Bool) (b n m q r t : ℕ) : Prop where
  nonempty : 0 < q
  edit : ∀ (j : Fin q) (z : BitString r) (x : Word), x.length ≤ m →
    (∀ d, (label b n j z d x).length = n) ∧
    toggle (label b n j z false x) (offset b r) = label b n j z true x
  dark : ∀ x : Word, x.length ≤ m → x ∉ sat.language → mass f b n q r x = q*2^r
  light : ∀ x : Word, x.length ≤ m → x ∈ sat.language → t*mass f b n q r x ≤ q*2^r

theorem mass_ineq {M : ℕ} (hx : x.length ≤ m)
    (ht : m*(2*t) ≤ q*scale b) (hu : 2*t*M ≤ 2^r) :
    t*(q*M + (collisions b (r+1) q x).card * 2^r) ≤ q*2^r := by
  have hv := (collision_bound b (r+1) q x).trans hx
  have hj : (collisions b (r+1) q x).card * (2*t) ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (by unfold scale;positivity : 0 < scale b)
    nlinarith only [Nat.mul_le_mul_right (2*t) hv,ht]
  nlinarith only [Nat.mul_le_mul_right (2^r) hj,Nat.mul_le_mul_left q hu]

theorem force_pairs {M : ℕ} (hb : q*(r+1) ≤ 2^b) (hn : m + reserve b r ≤ n)
    (ht : m*(2*t) ≤ q*scale b) (hu : 2*t*(2*M) ≤ 2^r)
    (hx : x.length ≤ m) (hp : x ∈ sat.language)
    (he : q*2^r < t*mass f b n q r x) :
    ∃ z > M, Nonempty (Pairs f n (offset b r) z x) := by
  apply dense_pairs hb ((Nat.add_le_add_right hx _).trans hn) hp
  exact Nat.lt_of_mul_lt_mul_left ((mass_ineq hx ht hu).trans_lt he)

theorem profile {M : ℕ} (h : Cap f n M) (hq : 0 < q) (hs : M < 2^r)
    (hb : q*(r+1) ≤ 2^b) (hn : m + reserve b r ≤ n)
    (ht : m*(2*t) ≤ q*scale b) (hu : 2*t*M ≤ 2^r) :
    Profile f b n m q r t := by
  have ha : r+1 ≤ 2^b := (Nat.le_mul_of_pos_left _ hq).trans hb
  have h' : (r+1)*(8*b+19)+24 ≤ n := by
    have hh := (Nat.le_add_left (reserve b r) m).trans hn
    unfold reserve at hh
    nlinarith only [hh,Nat.zero_le b]
  have hc := (h.uniform_first ha h' hs).1
  refine ⟨hq,fun j z x hx => ⟨fun d =>
    label_length j z d x hb ((Nat.add_le_add_right hx _).trans hn),
    label_switch n j z x hb false⟩,?_,?_⟩
  · intro x hx hp
    have he (j : Fin q) : same f b n r j x = univ :=
      all_same hc hb ((Nat.add_le_add_right hx _).trans hn) hp
    simp [mass,he,BitString]
  intro x hx hp
  have he := mass_le fun _ hj => same_le h hc hb ((Nat.add_le_add_right hx _).trans hn) hj hp
  exact (Nat.mul_le_mul_left t he).trans (mass_ineq hx ht hu)

end Control

end Suffix

end CloudGeometry

end QGCT.Cycles
