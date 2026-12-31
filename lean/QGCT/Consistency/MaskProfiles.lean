module

public import QGCT.Consistency.BoundaryRank
public import QGCT.Deletion.Outvotes

/-!
# One rejection profile across arbitrarily many input lengths

A mask is a set of assignments on the slots of a raw word. Prefixing
one exclusion clause for each address outside it leaves the original
word untouched. Apply the same program to every such prefix. On masks
with at most the original length many explicit addresses only, use
the prescribed verifier values. The mask of all addresses always uses
the input program itself.

The corresponding union matrix for the true language is a single
positive outer product. One wrong answer forces exponential rank and
exponential positive-semidefinite correction cost on the same input
and its extensions. No running time claim for constructing the matrix
is involved.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Reflection

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization Matrix

variable {α ι κ K : Type*} [Field K]


variable {r : ℕ}

/-- Projection of a full assignment onto a list of named coordinates. -/
def project (p : Fin r → ℕ) (τ : ℕ → Bool) : BitString r := fun i => τ (p i)

def clauseAt (p : Fin r → ℕ) (a : BitString r) : Clause ℕ :=
  List.ofFn fun i => (p i,!(a i))

def require (p : Fin r → ℕ) (s : Finset (BitString r)) : Formula :=
  sᶜ.toList.map (clauseAt p)

theorem excluded (p : Fin r → ℕ) (a : BitString r) (τ : ℕ → Bool) :
    Clause.eval τ (clauseAt p a) = true ↔ project p τ ≠ a := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨v,hv,ht⟩ he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact Bool.eq_not_iff.mp ht (congrFun he i)
  intro h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,Bool.eq_not_of_ne hi⟩

theorem allowed (p : Fin r → ℕ) (s : Finset (BitString r)) (τ : ℕ → Bool) :
    CNF.eval τ (require p s) = true ↔ project p τ ∈ s := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h
    by_contra hn
    exact (excluded p (project p τ) τ).mp
      (h _ (List.mem_map_of_mem (mem_toList.mpr (mem_compl.mpr hn)))) rfl
  intro h C hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  exact (excluded _ _ _).mpr fun he => (mem_compl.mp (mem_toList.mp ha)) (he ▸ h)

def label (x : Word) (i : Fin x.length) := (formula x).vars.getD i.val 0

theorem covers_vars {v : ℕ} (h : v ∈ (formula x).vars) : ∃ i, label x i = v := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  have hh : 2*(formula x).vars.length ≤ x.length := Prefix.decoded _
  exact ⟨⟨i,by omega⟩,by rw [label,List.getD_eq_getElem _ _ hi]; exact he⟩

def assign (p : Fin r → ℕ) (a : BitString r) (v : ℕ) :=
  if h : ∃ i, p i = v then a h.choose else false

theorem project_assign (p : Fin r → ℕ) (τ : ℕ → Bool) (i : Fin r) :
    assign p (project p τ) (p i) = τ (p i) := by
  have hi : ∃ j, p j = p i := ⟨i,rfl⟩
  rw [assign,dite_eq_left hi]
  exact congrArg τ hi.choose_spec

/-- This tests just one supplied address, including its consistency on
repeated occurrences of a variable. -/
def verifier (x : Word) (a : BitString x.length) :=
  project (label x) (assign (label x) a) = a ∧
    CNF.eval (assign (label x) a) (formula x) = true

theorem verified (x : Word) (τ : ℕ → Bool) (h : CNF.eval τ (formula x) = true) :
    verifier x (project (label x) τ) := by
  refine ⟨funext (project_assign _ _),?_⟩
  refine (CNF.eval_congr (τ := τ) ?_).trans h
  intro v hv
  obtain ⟨i,rfl⟩ := covers_vars hv
  exact project_assign _ _ _

def extended (x : Word) (s : Finset (BitString x.length)) : Word :=
  encCNF (require (label x) s) ++ x

theorem original (x : Word) : extended x univ = x := by
  have h : (univ : Finset (BitString x.length))ᶜ = ∅ := by ext; simp
  rw [extended,require,h,toList_empty,List.map_nil]
  rfl

theorem extension_length (x : Word) (s : Finset (BitString x.length)) :
    x.length ≤ (extended x s).length := by
  rw [extended,List.length_append]
  omega

theorem extended_semantics (x : Word) (s : Finset (BitString x.length)) :
    extended x s ∈ Prefix.sat.language ↔ ∃ a ∈ s, verifier x a := by
  rw [semantics,extended,Relay.read_prefix]
  simp only [CNF.eval_append,Bool.and_eq_true,allowed]
  constructor
  · rintro ⟨τ,ha,hv⟩
    exact ⟨_,ha,verified x τ hv⟩
  rintro ⟨a,ha,hh,hv⟩
  exact ⟨_,hh.symm ▸ ha,hv⟩

def reject (F : Set Word) (x : Word) (s : Finset (BitString x.length)) :=
  if s.card ≤ x.length then avoids (verifier x) s else extended x s ∉ F

theorem reject_sat (x : Word) :
    reject Prefix.sat.language x = avoids (verifier x) := by
  ext s
  unfold reject
  split
  · rfl
  change extended x s ∉ Prefix.sat.language ↔ _
  rw [extended_semantics]
  simp [avoids]

theorem reject_input (F : Set Word) (x : Word) :
    reject F x univ ↔ x ∉ F := by
  have h : (univ : Finset (BitString x.length)).card = 2^x.length := by
    simp [BitString]
  rw [reject,ite_eq_right (by rw [h]; exact Nat.lt_two_pow_self.not_ge),original]

theorem miss (he : ¬Right F x) :
    ∃ s, x.length < s.card ∧ Initial (reject F x) (verifier x) s := by
  have hh : ¬(reject F x univ ↔ avoids (verifier x) univ) := by
    have hs : avoids (verifier x) univ ↔ x ∉ Prefix.sat.language := by
      rw [← reject_sat]
      exact reject_input _ _
    rw [reject_input,hs]
    exact mt not_iff_not.mp he
  obtain ⟨s,_,hs⟩ := first hh
  refine ⟨s,?_,hs⟩
  by_contra! hn
  exact hs.fails (by rw [reject,ite_eq_left hn])


def profile (K : Type*) [Field K] (F : Set Word) (x : Word) :=
  moment K (reject F x)

theorem profile_rank (K : Type*) [Field K] (he : ¬Right F x) :
    2^(x.length+1) ≤ (profile K F x).rank + 1 := by
  obtain ⟨s,hs,hh⟩ := miss he
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans (hh.rank K)

theorem profile_cost (he : ¬Right F x) (hc : Correction (profile ℝ F x) b) :
    2^x.length ≤ b+1 := by
  obtain ⟨s,hs,hh⟩ := miss he
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : x.length ≤ s.card-1)).trans
    (hh.correction (card_pos.mp (by omega)) hc)

def Tail (F : Set Word) (N : ℕ) := ∀ x : Word, N < x.length → Right F x

variable {N : ℕ}

theorem Tail.reject_eq (h : Tail F N) (hx : N < x.length) :
    reject F x = avoids (verifier x) := by
  rw [← reject_sat]
  ext s
  have hh := h _ (hx.trans_le (extension_length x s))
  unfold Right at hh
  unfold reject
  split
  · rfl
  exact not_congr hh

theorem tail_rank_iff (K : Type*) [Field K] (F : Set Word) (N : ℕ) :
    Tail F N ↔ ∀ x : Word, N < x.length → (profile K F x).rank ≤ 1 := by
  constructor
  · intro h x hx
    rw [profile,h.reject_eq hx]
    exact genuine_small _ _
  intro h x hx
  by_contra he
  have hh := profile_rank K he
  have ht := h x hx
  have hb : 2^2 ≤ 2^(x.length+1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem tail_psd_iff (F : Set Word) (N : ℕ) :
    Tail F N ↔ ∀ x : Word, N < x.length → (profile ℝ F x).PosSemidef := by
  constructor
  · intro h x hx
    rw [profile,h.reject_eq hx]
    exact genuine_psd _
  intro h x hx
  by_contra he
  have hc : Correction (profile ℝ F x) 0 :=
    ⟨0,.zero,rank_zero.le,by rw [add_zero]; exact h _ hx⟩
  have hh := profile_cost he hc
  have ht := Nat.lt_two_pow_self (n := x.length)
  omega

theorem tail_correction_iff (F : Set Word) (N : ℕ) :
    Tail F N ↔ ∀ x : Word, N < x.length →
      ∃ b, b+1 < 2^x.length ∧ Correction (profile ℝ F x) b := by
  constructor
  · intro h x hx
    refine ⟨0,by have := Nat.lt_two_pow_self (n := x.length); omega,0,.zero,rank_zero.le,?_⟩
    rw [add_zero]
    exact (tail_psd_iff F N).mp h _ hx
  intro h x hx
  obtain ⟨b,hh,hc⟩ := h _ hx
  exact of_not_not fun he => hh.not_ge (profile_cost he hc)

theorem indexed_iff : YonedaAI.UniformGoal ↔
    ∀ i N, ∃ x : Word, N < x.length ∧
      (∀ (K : Type) [Field K], 2^(x.length+1) ≤ (profile K (Uniform.Search.base i) x).rank+1) ∧
      ∀ b, Correction (profile ℝ (Uniform.Search.base i) x) b → 2^x.length ≤ b+1 := by
  constructor
  · intro h i N
    obtain ⟨x,hx,he⟩ := wrong_long h (Uniform.Search.base_poly i) (N+1)
    exact ⟨x,hx,fun K _ => profile_rank K he,fun _ => profile_cost he⟩
  intro h
  rw [uniform_sat]
  intro hp
  obtain ⟨i,hi⟩ := Uniform.Search.exhaustive hp
  obtain ⟨x,hx,_,hc⟩ := h i 0
  have ht : Tail (Uniform.Search.base i) 0 := by rw [hi]; exact fun _ _ => Iff.rfl
  obtain ⟨b,hb,hq⟩ := (tail_correction_iff _ _).mp ht x hx
  exact hb.not_ge (hc _ hq)

end QGCT.Consistency.Reflection
