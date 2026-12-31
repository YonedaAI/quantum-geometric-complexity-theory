module

public import QGCT.Gap.TwoCopyRanks

/-!
# A 68-input Boolean output costing at most twelve gates per pair

Four controls choose a middle branch. The other 64 bits supply
the Hamming weight. Complementation exchanges the two exterior
states and preserves the type of every middle branch.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.TwoCopy

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

abbrev Input := BitString 68

def flag (x : Input) : BitString 4 := fun i => x (Fin.castAdd 64 i)
def dataBits (x : Input) : BitString 64 := fun i => x (Fin.natAdd 4 i)
def size (x : Input) := BitString.weight (flag x)
def count (x : Input) := BitString.weight (dataBits x)

def state (x : Input) : State :=
  if size x < 2 then bottom else if 2 < size x then top else
    if flag x 0 = flag x 1 then low (count x) else high (64-count x)

def u (x : Input) := (state x).u
def v (x : Input) := (state x).v
def z (x : Input) := (state x).z
def target (x : Input) := (state x).bit

variable {x y : Input}

theorem flag_mono : Monotone flag := fun _ _ h i => h (Fin.castAdd 64 i)

theorem count_mono : Monotone count :=
  fun _ _ h => BitString.monotone_weight (fun i => h (Fin.natAdd 4 i))

theorem count_le (x : Input) : count x ≤ 64 := BitString.weight_le_length _

theorem size_le (x : Input) : size x ≤ 4 := BitString.weight_le_length _

theorem size_mirror (x : Input) : size (mirror x) = 4-size x := by
  simpa only [Fintype.card_fin] using! BitString.weight_not (flag x)

theorem count_mirror (x : Input) : count (mirror x) = 64-count x := by
  simpa only [Fintype.card_fin] using! BitString.weight_not (dataBits x)

theorem state_bound (x : Input) : Bounded (state x) := by
  unfold state
  split_ifs
  · exact low_bound 0
  · exact high_bound 0
  · exact low_bound _
  exact high_bound _

theorem bottom_order (x : Input) : Ordered bottom (state x) := by
  unfold state
  split_ifs
  · exact low_order le_rfl
  · exact low_top 0
  · exact low_order (Nat.zero_le _)
  exact bottom_high _

theorem top_order (x : Input) : Ordered (state x) top := by
  unfold state
  split_ifs
  · exact low_top 0
  · exact high_order le_rfl
  · exact low_top _
  exact high_order (Nat.zero_le _)

theorem state_order (h : x ≤ y) : Ordered (state x) (state y) := by
  have hs : size x ≤ size y := BitString.monotone_weight (flag_mono h)
  by_cases hl : size x < 2
  · rw [show state x = bottom by simp [state,hl]]
    exact bottom_order y
  by_cases hu : 2 < size y
  · rw [show state y = top by simp [state,hu,show ¬ size y < 2 by omega]]
    exact top_order x
  have he : flag x = flag y := BitString.eq_of_le_of_weight_eq (flag_mono h)
    (show size x = size y by omega)
  simp only [state,show size x = 2 by omega,show size y = 2 by omega,
    lt_self_iff_false,ite_false,he]
  split
  · exact low_order (count_mono h)
  exact high_order (Nat.sub_le_sub_left (count_mono h) _)

theorem ranks : TwoRanks u v z target where
  left _ _ h := (state_order h).left
  right _ _ h := (state_order h).right
  both _ _ h := (state_order h).both
  ordered _ _ h := (state_order h).ordered
  same _ _ h := (state_order h).same

theorem state_pair (x : Input) : u x + u (mirror x) < 15 ∧ 15 < v x + v (mirror x) := by
  have hs := size_le x
  have hw := count_le x
  by_cases hl : size x < 2
  · have he : state (mirror x) = top := by
      rw [state,size_mirror,ite_eq_right (by omega),ite_eq_left (by omega)]
    rw [u,u,v,v,he,show state x = bottom by simp [state,hl]]
    decide
  by_cases hu : 2 < size x
  · have he : state (mirror x) = bottom := by
      rw [state,size_mirror,ite_eq_left (by omega)]
    rw [u,u,v,v,he,show state x = top by simp [state,hl,hu]]
    decide
  have he : size x = 2 := by omega
  have hm : size (mirror x) = 2 := by rw [size_mirror,he]
  have hf : flag (mirror x) 0 = flag (mirror x) 1 ↔ flag x 0 = flag x 1 := by
    change (!(flag x 0)) = (!(flag x 1)) ↔ _
    simp
  simp only [u,v,state,he,hm,lt_self_iff_false,ite_false,hf,count_mirror]
  split
  · exact low_pair (by omega)
  exact high_pair (by omega)

theorem two_upper : invariantCost 2 {target} 2 ≤ 12 :=
  ranks.batch (H := 15) (k := 4) (j := 2)
    (fun x => (state_pair x).1) (fun x => (state_pair x).2) (fun x => (state_bound x).2.1)
    (by decide) (fun x => Nat.lt_succ_of_le (state_bound x).2.2)

end QGCT.Gap.Slices.TwoCopy
