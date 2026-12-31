module

public import QGCT.Quantum.SatReuseFair

/-!
# One capacity graph simultaneously separating every stored signal
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n k m : ℕ} {C : Circuit signature n 1}

variable (h : 3*m ≤ k)

lemma sample_exists (a b : BitString m) (c : Bool) :
    ∃ x, checks h x = a ∧ tag h x = b ∧ parity (k+1) x = c := by
  have hn := card_pos.mp ((show 0 < 2^(k-2*m) by positivity).trans_eq (independent h a b c).symm)
  obtain ⟨x,hx⟩ := hn
  exact ⟨x,(mem_filter.mp hx).2⟩

lemma distinct : Function.Injective (fun i : Fin m => fun x => checks h x i) := by
  intro i j e
  obtain ⟨x,hx,_⟩ := sample_exists h (fun u => decide (u = i)) 0 false
  have hu := congrFun e x
  simpa [hx,eq_comm] using hu

lemma choose_shared :
    ∃ g : Fin m ↪ Fin (chain k).size, (∀ i, Twice (chain k).program (.gate (g i))) ∧
      ∀ i x, observe (chain k) id (.gate (g i)) x = checks h x i := by
  have hs (i : Fin m) : ∃ g, Twice (chain k).program (.gate g) ∧
      observe (chain k) id (.gate g) = fun x => checks h x i :=
    actual (k:=k) (j:=m+i.val) (by omega) (by omega)
  choose g hg he using hs
  have hi : Function.Injective g := by
    intro i j h
    apply distinct _
    exact (he i).symm.trans ((congrArg
      (fun m => observe (chain k) id (.gate m)) h).trans (he j))
  exact ⟨⟨g,hi⟩,hg,fun i => congrFun (he i)⟩

def mask (i : Fin m) : BitString (k+1) :=
  fun j => if j = source h i then true else false

lemma packing : OddPacking (mask h) (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one,fun i => ?_,fun j => ?_⟩
  · rw [parity,parityOn_eq_sum,sum_eq_single (source h i)]
    · simp [mask]
    · intro u _ hu
      simp [mask,hu]
      rfl
    simp
  by_cases hj : ∃ i, j = source h i
  · obtain ⟨i,rfl⟩ := hj
    rw [sum_eq_single i]
    · simp [mask]
    · intro u _ hu
      simp [mask,source,Fin.ext_iff,show i.val ≠ u.val from fun hv => hu (Fin.ext hv.symm)]
    simp
  have hz (i) : j ≠ source h i := fun he => hj ⟨i,he⟩
  simp [mask,hz]

lemma tag_shift (i : Fin m) (x : BitString (k+1)) : tag h (x+mask h i) = tag h x := by
  funext j
  have hn : label h j ≠ source h i := by simp [label,source,Fin.ext_iff];omega
  simp [tag,mask,hn,Bool.add_eq_xor]

lemma check_shift (i j : Fin m) (x : BitString (k+1)) :
    checks h (x+mask h i) j = !checks h x j := by
  have he : parityOn (Iic (pivot h j)) (mask h i) = true := by
    rw [parityOn_eq_sum,sum_eq_single (source h i)]
    · simp [mask]
    · intro u _ hu
      simp [mask,hu]
      rfl
    simp [pivot,source,Fin.le_def]
    omega
  simp [checks,parityOn_add,he]


end QGCT.Quantum.SatReuse
