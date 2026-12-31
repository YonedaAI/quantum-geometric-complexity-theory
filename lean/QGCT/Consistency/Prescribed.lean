module

public import QGCT.Consistency.Across

/-!
# The surviving coordinates of one entire prefix class

Every sparse assignment in the interval leaves all unmarked
pairs jointly sensitive at both parities. No additional guard
is inserted into the prefix.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.LocalBits

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}

def segment (n p : ℕ) :=
  (univ : Finset (Fin n)).filter fun i => p+17 ≤ i.val ∧ i.val+19 ≤ n

theorem length (n p : ℕ) : (segment n p).card = n-p-35 := by
  have he : (segment n p).image Fin.val = Ico (p+17) (n-18) := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hb⟩ := (mem_filter.mp hj).2
      exact mem_Ico.mpr ⟨ha,by omega⟩
    intro h
    obtain ⟨ha,hb⟩ := mem_Ico.mp h
    exact mem_image.mpr ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,ha,by simpa using
      (show i+19 ≤ n by omega)⟩,rfl⟩
  have := congrArg Finset.card he
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at this
  omega

def marks (h : Spread 11 B) (w : BitString n) : Pattern where
  sites := B.image Fin.val
  want := fun i => if hi : i < n then w ⟨i,hi⟩ else false
  apart := by
    intro i hi j hj hij
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    have hh := h hl hm (Fin.ne_of_lt hij)
    unfold Far at hh
    omega


theorem room (hb : B ⊆ segment n p) (h : Spread 11 B) (w : BitString n) :
    Begins (marks h w) p ∧ Ends (marks h w) n := by
  have hh (k) (hk : k ∈ (marks h w).sites) : p+17 ≤ k ∧ k+19 ≤ n := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact (mem_filter.mp (hb hi)).2
  constructor
  · intro h
    have := hh _ h
    omega
  intro k hk
  have := hh k hk
  exact ⟨by omega,by omega⟩

theorem marks_fit (hb : B ⊆ segment n z.length) (h : Spread 11 B)
    (hu : List.ofFn u = z ++ x) (hc : AgreesAt (marks h w) z.length x) :
    setBits B w u = u := by
  funext l
  by_cases hl : l ∈ B
  · have hv := (mem_filter.mp (hb hl)).2.1
    have hi := congrArg List.length hu
    rw [List.length_ofFn,List.length_append] at hi
    have he : z.length+(l.val-z.length) = l.val := by omega
    have hm : z.length+(l.val-z.length) ∈ (marks h w).sites := by
      rw [he]
      exact mem_image_of_mem _ hl
    have hh := hc _ (by omega) hm
    rw [he] at hh
    rw [setBits,ite_eq_left hl,←bit_value hu (l := l) (by omega),bit,hh]
    simp [marks]
  exact ite_eq_right hl


variable {tag : BitString r}

theorem fire (ht : Decodes f n e (Locks.code tag)) (hu : List.ofFn u = Locks.code tag ++ x)
    (hv : setBits B w u = u) (hl : l ∉ B) (hp : (Locks.code tag).length ≤ l.val)
    (hx : Move x (l.val-(Locks.code tag).length) a) :
    Pruning.Active (slice f n ∘ setBits B w) l u := by
  refine ⟨Function.update u l (!(u l)),⟨by simp,fun i hi => (Function.update_of_ne hi _ _).symm⟩,?_⟩
  have hn := congrArg List.length hu
  rw [List.length_ofFn,List.length_append] at hn
  have hy := tracks ht (by rw [turn,List.length_set]; omega : (Locks.code tag).length +
    (turn x (l.val-(Locks.code tag).length)).length = n) hx.2.2
  simp only [Function.comp_apply,hv,assign_update hv hl,slice,updated,hu,
    List.set_append_right _ _ hp]
  rw [tracks ht hn.symm hx.2.1]
  rw [turn,bit_value hu hp] at hy
  rw [hy]
  cases a <;> cases e <;> decide

theorem survive_pair (ht : Decodes f n e (Locks.code tag)) (hb : B ⊆ segment n (Locks.code tag).length)
    (hs : Spread 11 B) (w : BitString n) (hl : l ∈ segment n (Locks.code tag).length \ B)
    (hh : h ∈ segment n (Locks.code tag).length \ B) (hlh : l < h) :
    Cross (slice f n ∘ setBits B w) l h := by
  intro b
  obtain ⟨hp,hq⟩ := room hb hs w
  obtain ⟨hl,hl'⟩ := mem_sdiff.mp hl
  obtain ⟨hh,hh'⟩ := mem_sdiff.mp hh
  have h₁ := (mem_filter.mp hl).2.1
  have h₂ := (mem_filter.mp hh).2.2
  let d := h.val-l.val
  have hd : d ≠ 0 := by unfold d; omega
  have hg : l.val+d = h.val := by unfold d; omega
  have hn (j : Fin n) (hj : j ∉ B) : j.val ∉ (marks hs w).sites := by
    intro hy
    obtain ⟨i,hi,he⟩ := mem_image.mp hy
    exact hj ((Fin.ext he) ▸ hi)
  obtain ⟨x,hx,hc,hx'⟩ := spans (i := l.val) (d := d) hp hq (hn _ hl')
    (by rw [hg]; exact hn _ hh') h₁ (by omega) b
  obtain ⟨u,hu⟩ := encode (show (Locks.code tag ++ x).length = n by rw [List.length_append,hx])
  rw [Fire,ite_eq_right hd,show l.val-(Locks.code tag).length+d = h.val-(Locks.code tag).length by omega] at hx'
  obtain ⟨a,ha,hb',he⟩ := hx'
  have hv := marks_fit hb hs hu hc
  refine ⟨u,fire ht hu hv hl' (by omega) ha,fire ht hu hv hh' (by omega) hb',?_⟩
  rwa [bit_value hu (l := l) (by omega),bit_value hu (l := h) (by omega)] at he

theorem survives (ht : Decodes f n e (Locks.code tag)) : Survives (slice f n) (segment n (Locks.code tag).length) 11 := by
  intro B hb hs w i hi j hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact survive_pair ht hb hs w hi hj h
  exact (survive_pair ht hb hs w hj hi h).swap


end QGCT.Consistency.LocalBits
