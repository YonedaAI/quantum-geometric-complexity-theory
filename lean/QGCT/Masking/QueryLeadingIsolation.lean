module

public import QGCT.Masking.QueryLeadingPartial

/-!
# Sparse synthesis with a separate occupancy cost

Project into buckets and store the remaining word only where the
bucket contains a unique accepted address. The occupancy test itself
is sparse and the exact correction covers unresolved addresses.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits Cslib.Circuits.Boolean QGCT.Moments QGCT.Voting
open scoped Classical

namespace Coherent.Leading

open Entropy (index backlog)

variable {n u p w k m : ℕ}

theorem store (h : Interpolates u p w) (hw : w ≤ 2^k)
    (T : Finset (BitString k)) (ht : #T ≤ w) (r : BitString k → BitString m) :
    ∃ v : BitString k → BitString m, (∀ x ∈ T, v x = r x) ∧
      u*p*poolCost (coordinates v) ≤ m*((u+2)*w+u*p*(24*k)) := by
  choose f hf hc using (fun i : Fin m => h k hw T ht (fun x => r x i))
  refine ⟨fun x i => f i x,fun x hx => funext (fun i => hf i x hx),?_⟩
  apply (Nat.mul_le_mul_left _ (range_cost _)).trans
  rw [mul_sum]
  exact (sum_le_sum (s := univ) (fun i _ => hc i)).trans_eq (by simp)

theorem isolate (h : Interpolates u p w) (hw : w ≤ 2^k)
    (W : Fin k → BitString m) (S : Finset (BitString (k+m))) (hs : #S ≤ w) :
    ∃ (U : Finset (BitString k)) (r : BitString k → BitString m), #U ≤ w ∧
      u*p*poolCost (coordinates r) ≤ m*((u+2)*w+u*p*(24*k)) ∧
      Entropy.table S = fun x => Entropy.read W (Entropy.table U) r x || Entropy.table (backlog W S) x := by
  let T := S \ backlog W S
  let U := T.image (index W)
  let e : T → BitString k := fun x => index W x.val
  have hi : Function.Injective e := by
    intro x y he
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp x.property
    apply Subtype.ext
    by_contra hn
    exact hx' (mem_image.mpr ⟨(x.val,y.val),mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨hx,(mem_sdiff.mp y.property).1,hn⟩,he⟩,rfl⟩)
  have ht : #U ≤ w := card_image_le.trans ((card_le_card sdiff_subset).trans hs)
  let u₀ := Function.extend e (fun x => back k m x.val) (fun _ => origin m)
  obtain ⟨r,ha,hc⟩ := store h hw U ht u₀
  have hr (x : BitString (k+m)) (hx : x ∈ T) : r (index W x) = back k m x :=
    (ha _ (mem_image_of_mem _ hx)).trans
      (hi.extend_apply (fun y => back k m y.val) (fun _ => origin m) ⟨x,hx⟩)
  have hb (x : BitString (k+m)) : Entropy.read W (Entropy.table U) r x = true ↔ x ∈ T := by
    simp only [Entropy.read,Entropy.table,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨?_,fun hx => ⟨mem_image_of_mem _ hx,hr x hx⟩⟩
    rintro ⟨hh,hx⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp hh
    have hu : y = x := Entropy.unique W he ((hr y hy).symm.trans (by rw [he]; exact hx))
    exact hu ▸ hy
  refine ⟨U,r,ht,hc,?_⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,hb]
  simp only [Entropy.table,decide_eq_true_eq]
  constructor
  · intro hx
    by_cases hh : x ∈ backlog W S
    · exact Or.inr hh
    exact Or.inl (mem_sdiff.mpr ⟨hx,hh⟩)
  rintro (hx|hx)
  · exact (mem_sdiff.mp hx).1
  obtain ⟨⟨y,z⟩,hy,rfl⟩ := mem_image.mp hx
  exact (mem_offDiag.mp (mem_filter.mp hy).1).1

theorem cost (h : Interpolates u p w) (hw : w ≤ 2^k)
    (S : Finset (BitString (k+m))) (hs : #S ≤ w) :
    ∃ U : Finset (BitString k), #U ≤ w ∧ ∃ z : ℕ, 2^k*z ≤ w*w ∧
      u*p*size (Entropy.table S) ≤ m*((u+2)*w+u*p*(24*k)) + u*p*
        (size (Entropy.table U) + 2*(k*(6*(m+1)+4)) + (m*6+2) + z*(2*(k+m)+2) + 2) := by
  obtain ⟨W,hW⟩ := Entropy.project S
  obtain ⟨U,r,hU,hr,he⟩ := isolate h hw W S hs
  let R := backlog W S
  refine ⟨U,hU,#R,hW.trans (Nat.mul_le_mul hs hs),?_⟩
  have hd : size (Entropy.table R) ≤ #R * (2*(k+m)+2) + 1 := by
    have hx := Synthesis.exists_mem R (fun y x => decide (x = y))
      (fun _ => 2*(k+m)+1) (fun y _ => synthesis_minterm id y)
    unfold Entropy.table
    simpa [size] using hx.complexity_le
  rw [he]
  apply (Nat.mul_le_mul_left _ (Entropy.size_or (Entropy.read W (Entropy.table U) r) (Entropy.table R))).trans
  linarith only [hr,Nat.mul_le_mul_left (u*p) hd,
    Nat.mul_le_mul_left (u*p) (Entropy.read_cost W (Entropy.table U) r)]

end Coherent.Leading

end QGCT.Masking
