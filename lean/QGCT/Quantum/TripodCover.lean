module

public import QGCT.Quantum.TripodRepeated

/-!
# Every terminal pays or has a distinct obstruction

The mixed assignments use at most four labels. At a terminal with two outside users the three-leaf assignment applies. Otherwise all users can be controlled at once, except when a successor is charged to the blocked-wire count.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}

variable (ht : 2*(k+1)^t+2 < m)

include f hc ht

theorem Fan.pays (D : Fan A k t y) (h : D.Clear) : y ∈ payable A k t := by
  refine mem_filter.mpr ⟨D.mem,⟨⟨y,D.labels,D.bits,D.gates,{D.removed},?_,
    D.outputs f h,?_,?_,?_,fun _ => D.gates_open f,fun _ => D.gates_claim,
    singleton_subset_iff.mpr D.removed_mem,?_,?_⟩,rfl⟩⟩
  · rw [D.inputs]
    exact user_bound f hc ht D.mem D.narrow
  · intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact (D.arm v).free
  · intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact ⟨v.val,D.raw v⟩
  · exact fun _ hi _ => D.all_readers hi
  · intro g hg r er
    rw [mem_singleton.mp hg] at er
    exact D.sealed f er
  intro g hg hn
  exact D.saved f hg (mt mem_singleton.mpr hn)

theorem unpaid (hy : y ∈ terminals A k t) (hn : y ∉ payable A k t) :
    ∃ w ∈ obstacles A, Points C y w := by
  have hx : (external A k t y).card ≤ 1 :=
    le_of_not_gt fun h => hn (fanout f hc ht hy h)
  obtain ⟨D⟩ := fan f hy hx
  exact D.failed fun e => hn (D.pays f hc ht e)

theorem cover :
    ∃ S : Finset (Payment A k t), Batch S ∧
      (terminals A k t).card ≤ 27*S.card+4*(extra A).card+(stubs A).card := by
  obtain ⟨S,D,hS⟩ := pack f hc ht
  have h : (terminals A k t \ payable A k t).card ≤ (stubs A).card+(extra A).card :=
    obstacle_count fun y hy => unpaid f hc ht (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
  have hp : (terminals A k t).card ≤ (terminals A k t \ payable A k t).card+
      (payable A k t).card := card_le_card_sdiff_add_card
  exact ⟨S,D,by omega⟩

open QGCT.Quantum.Promised (depth clean)

theorem bound (ha : Pruned A) (hs : ∀ p ∈ A, Tied p)
    (hk : 0 < k) (hm : 12*depth k+30 ≤ m)
    (hm' : Localize.margin k ≤ m-1) (hm'' : 42 ≤ m) :
    ∃ n, 30*(m*(m-1)) ≤ 8*C.size+30*(clean A).card+
      208*A.card+84*(extra A).card+50*(leftovers A).card+54*n+
      8*((large C k).card+(transition A k t).card)+304*m+332 ∧
    3*k*(m*(m-1))+k*(A.card+(extra A).card+(leftovers A).card+n) ≤
      (k+55512)*C.size+196*(m*(m-1)) := by
  obtain ⟨S,D,hS⟩ := cover f hc ht
  refine ⟨S.card,?_,D.charge f.toPack ha hk hm hm' hc⟩
  have := structure_count f hc hm'' hs ht
  omega

end QGCT.Quantum.Tripod
