module

public import QGCT.Cycles.SatCloudMarginal

/-!
# Charging the outer address tags in addition to the terminal block

Each potential early outer stop is coupled to an empty clause.
Every such perturbation vanishes on every suffix after taking its
terminal alternating coefficient.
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

namespace Census

namespace Marginal
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

variable {A : Type*} [AddCommGroup A] {φ : Bool → A}

theorem network_snoc (u : BitString d) (s : ℕ) (W : List Word) (x y : Word) :
    network u s W x ++ y = network u s W (x ++ y) := by
  induction W generalizing s with
  | nil => rfl
  | cons w W ih => rw [network,network,List.append_assoc,ih]

theorem network_charge (W : List Word) (x : Word) (hf : OddFaithful φ)
    (hl : Low n k (φ ∘ f)) (hm : 1 ≤ m)
    (hp : (W.flatMap delimit ++ x).length+m = n)
    (ho : total m (fun y => f (W.flatMap delimit ++ x ++ y)) = 1)
    (hc : Unified f n c) : capacity W + m ≤ k := by
  refine charge hf hl hm hp ho hc (fun j hj => ?_)
  refine ⟨_,network_layout 0 j W x,fun u => ?_,network_on ..,fun u hu y _ => ?_⟩
  · rw [← network_on 0 (j+1) W x,network_length,network_length]
  rw [network_snoc]
  obtain ⟨_,_,_,hn⟩ := network_isolated W (x ++ y) hj
  exact hn u hu

def body (b : ℕ) (z : BitString r) :=
  List.ofFn fun i => delimit (delimit (encNat (address b z i)) ++ [z i])

theorem body_eq (b : ℕ) (z : BitString r) :
    encCNF (lead b z) = (body b z).flatMap delimit := series_as_frames ..

theorem body_capacity (z : BitString r) (hr : r < 2^b) :
    capacity (body b z) = r*(4*b+13) := by
  have hl := network_length (on 0) 0 (body b z) []
  rw [network_on,← body_eq,List.append_nil,lead_length _ hr,
    show (body b z).length = r from List.length_ofFn,List.length_nil] at hl
  nlinarith only [hl]

theorem pre_charge {z : BitString r} (hf : OddFaithful φ) (hl : Low n k (φ ∘ f))
    (hm : 1 ≤ m) (hr : r < 2^b)
    (hp : (pre b L z).length+m = n)
    (ho : total m (fun y => f (pre b L z ++ y)) = 1) (hc : Unified f n c) :
    r*(4*b+13)+m ≤ k := by
  unfold pre at hp ho
  rw [body_eq] at hp
  simp only [body_eq] at ho
  rw [← body_capacity z hr]
  exact network_charge _ _ hf hl hm hp ho hc

def loss (r : ℕ) := r*(4*r.size+14)+16*r.size+117

theorem order (hf : OddFaithful φ) (hl : Low n k (φ ∘ f)) (h : Cap f n M)
    (hr : 1 ≤ r) (hs : M < 2^r) (hn : overhead r+1 ≤ n) :
    n ≤ k + loss r := by
  have hb : 1 ≤ r.size := Nat.size_pos.mpr hr
  have hr' : r < 2^r.size := Nat.size_le.mp le_rfl
  have hh : (r+1)*(8*r.size+19)+24 ≤ n := by
    unfold overhead margin extent at hn
    nlinarith only [hn,hr,hb]
  have hc := (h.uniform_first hr' hh hs).1
  obtain ⟨m,hm,_,he,E,hE,hz⟩ := cap_odd_blocks h hb hr' hn hs
  obtain ⟨z,_,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show E.card < (univ : Finset (BitString r)).card by simpa [BitString] using hE.trans_lt hs)
  have hw := pre_charge hf hl hm hr' (hz z hz').1 (hz z hz').2 hc
  unfold margin extent at he
  unfold loss
  nlinarith only [he,hw]


end Marginal

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
