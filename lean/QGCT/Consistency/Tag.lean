module

public import QGCT.Consistency.Activation

/-!
# The gate bound inside one fixed pin prefix

The full table on a single fixed prefix suffices. A guard fixing
the first four names to false provides all the sensitive points
for separated restrictions. A different guard may be used to
show the four original corners before any input is fixed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Fragment

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


variable {tag : BitString r} {P : Assignment → Prop}

theorem pinned (tag : BitString r) (h : Plain x P) {q : Prop}
    (hn : ∀ τ, P τ → q) (hs : q → ∃ σ, ∀ τ, Agrees τ σ → P τ) :
    Locks.code tag ++ x ∈ Prefix.sat.language ↔ q := by
  have hh : Tagged (fun u : BitString r => Locks.code u ++ x) P :=
    ((Tagged.insert r).append h).congr (by simp)
  exact hh.correct tag hn hs

def guard (tag : BitString r) := Locks.code tag ++ encCNF (fix dark)

theorem guard_size (tag : BitString r) : (guard tag).length = extent r + 84 := by
  rw [guard,List.length_append,Locks.code_size,fix_size]

theorem tracks (h : Decodes f n e (Locks.code tag)) : Tracks f n (guard tag) e := by
  intro x a hl hv
  obtain ⟨φ,hx,hφ⟩ := hv
  have hc : Plain x (fun τ => CNF.eval τ φ = true) := ⟨φ,hx,fun _ => Iff.rfl⟩
  have hs : guard tag ++ x ∈ Prefix.sat.language ↔ a = true := by
    rw [guard,List.append_assoc]
    apply pinned tag ((fixed dark).append hc)
    · exact fun τ ht => (hφ _ ht.1).symm.trans ht.2
    intro ha
    exact ⟨dark,fun τ ht => ⟨ht,(hφ τ ht).trans ha⟩⟩
  have he : f (guard tag ++ x) ≠ e ↔ a = true := by
    refine Iff.trans ?_ hs
    rw [guard,List.append_assoc]
    apply h
    rw [←List.append_assoc,←guard,List.length_append,hl]
  exact (show ∀ a b e : Bool, (b ≠ e ↔ a = true) → b = (a ^^ e) by decide) _ _ _ he

def region (n p : ℕ) :=
  (univ : Finset (Fin n)).filter fun i => p+118 ≤ i.val ∧ i.val+37 ≤ n

theorem width (n p : ℕ) : (region n p).card = n-p-154 := by
  have he : (region n p).image Fin.val = Ico (p+118) (n-36) := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hb⟩ := (mem_filter.mp hj).2
      exact mem_Ico.mpr ⟨ha,by omega⟩
    intro h
    obtain ⟨ha,hb⟩ := mem_Ico.mp h
    exact mem_image.mpr ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,ha,by simpa using
      (show i+37 ≤ n by omega)⟩,rfl⟩
  have := congrArg Finset.card he
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at this
  omega

theorem retains (h : Decodes f n e (Locks.code tag)) :
    Survives (slice f n) (region n (extent r)) 55 := by
  have hh : region n (extent r) ⊆ segment n (guard tag).length := by
    intro i hi
    obtain ⟨ha,hb⟩ := (mem_filter.mp hi).2
    rw [guard_size]
    exact mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩
  intro B hb hs w i hi j hj hn
  exact survives (tracks h) _ (hb.trans hh) hs w i (sdiff_subset_sdiff hh Subset.rfl hi) j
    (sdiff_subset_sdiff hh Subset.rfl hj) hn

theorem parity (h : Decodes f n e (Locks.code tag))
    (hx : extent r + x.length = i) (hy : i+1+y.length = j) (hz : j+1+z.length = n)
    (hp : ∀ a c : Bool, Locks.code tag ++ fill x y z a c ∈ Prefix.sat.language ↔ (a ^^ c) = b) :
    Reads f n i j := by
  refine ⟨Locks.code tag ++ x,y,z,by rw [List.length_append,Locks.code_size,hx],hy,hz,
    (!b ^^ e),fun a c => ?_⟩
  have hlen : (Locks.code tag ++ fill x y z a c).length = n := by
    rw [List.length_append,Locks.code_size,filled]
    omega
  have he := (h _ hlen).trans (hp a c)
  rw [show fill (Locks.code tag ++ x) y z a c = Locks.code tag ++ fill x y z a c by simp [fill]]
  exact (show ∀ a c v b e : Bool, (v ≠ e ↔ (a ^^ c) = b) → v = (a ^^ c ^^ (!b ^^ e))
    by decide) _ _ _ _ _ he

end QGCT.Consistency.Fragment
