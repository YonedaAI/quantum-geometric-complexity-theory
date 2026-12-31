module

public import QGCT.Gap.DirectDetector

/-!
# Counting live and inactive operands

Each active occurrence pays for at most one unit of
simulation or a live vertex. Every live argument of a
gate with an inactive sibling and an inactive output
leaves a full unit unused.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {D : BitString n → Prop} {P : Scheme D} {x y z f : Wire n} {i j : Fin n}
  {s t a b : BitString n}

variable {r : ℕ} {S T : Pool r} {u v w : Wire r} {W : Finset (Wire r)} {G : Finset (Wire n)}

variable {ρ : Slice n r}

def liveSet (ρ : Slice n r) (P : Scheme D) := P.all.filter ρ.Live
def coldSet (ρ : Slice n r) (P : Scheme D) := P.all.filter ρ.Cold

def loss (ρ : Slice n r) (P : Scheme D) (z : Wire n) :=
  (liveSet ρ P ∩ P.args z).card - (toll ρ P z + if ρ.Live z then 1 else 0)

def losses (ρ : Slice n r) (P : Scheme D) := ∑ z ∈ P.gates, loss ρ P z

theorem live_parent (hz : z ∈ P.gates) (h : ρ.Live z) :
    ∃ x ∈ P.args z, ρ.Live x := by
  by_contra! hn
  obtain ⟨x,y,_,he,hh⟩ := P.valid _ hz
  have hx : ρ.Cold x := by_contra (hn x (by simp [he]))
  have hy : ρ.Cold y := by_contra (hn y (by simp [he]))
  apply h
  intro s hs
  exact by_contra fun he => (hh.dep _ _ he).elim (fun ha => ha (hx s hs)) (fun ha => ha (hy s hs))

theorem gate_charge (ρ : Slice n r) (hz : z ∈ P.gates) :
    toll ρ P z + (if ρ.Live z then 1 else 0) + loss ρ P z =
      (liveSet ρ P ∩ P.args z).card := by
  apply Nat.add_sub_of_le
  unfold toll
  split
  · next h =>
    have hs : P.args z ⊆ liveSet ρ P :=
      fun _ hx => mem_filter.mpr ⟨P.source hz hx,h _ hx⟩
    obtain ⟨x,y,hn,ha,_⟩ := P.valid _ hz
    rw [inter_eq_right.mpr hs,ha,card_pair hn]
    split <;> decide
  split
  · next h =>
    obtain ⟨x,hx,hl⟩ := live_parent hz h
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨P.source hz hx,hl⟩,hx⟩⟩
  exact Nat.zero_le _

theorem lossless (h : losses ρ P = 0) (hz : z ∈ P.gates)
    (hx : x ∈ P.args z) (hy : y ∈ P.args z) (hc : ρ.Cold z) (ha : ρ.Cold x) : ρ.Cold y := by
  by_contra hn
  have hb : 0 < (liveSet ρ P ∩ P.args z).card :=
    card_pos.mpr ⟨y,mem_inter.mpr ⟨mem_filter.mpr ⟨P.source hz hy,hn⟩,hy⟩⟩
  have ht : ¬ ∀ w ∈ P.args z, ρ.Live w := fun hu => hu x hx ha
  have hu := gate_charge ρ hz
  rw [toll,ite_eq_right ht,ite_eq_right (show ¬ ρ.Live z from fun he => he hc)] at hu
  have hl : loss ρ P z ≤ losses ρ P := single_le_sum (f:=loss ρ P) (fun _ _ => Nat.zero_le _) hz
  omega

theorem card_live_inputs (ρ : Slice n r) : ((base n).filter ρ.Live).card + ρ.hidden.card ≤ r := by
  have hs : (base n).filter ρ.Live ⊆ (univ \ ρ.hidden).image (fun j => source (ρ.free j)) := by
    intro x hx
    obtain ⟨ha,hh⟩ := mem_filter.mp hx
    obtain ⟨i,rfl⟩ := mem_base.mp ha
    rcases ρ.inputs i with ⟨c,hc⟩|⟨j,rfl,hj⟩
    · exact (hh (fun s _ => (hc s).trans (hc _).symm)).elim
    have hn : j ∉ ρ.hidden := by
      intro hm
      exact hh (by
        intro a ha
        simp [source,hj,ground,(mem_filter.mp hm).2 a ha])
    exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,hn⟩,rfl⟩
  apply (Nat.add_le_add_right ((card_le_card hs).trans card_image_le) _).trans
  rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]

theorem card_live (ρ : Slice n r) (P : Scheme D) :
    (liveSet ρ P).card + ρ.hidden.card ≤ r + (P.gates.filter ρ.Live).card := by
  rw [liveSet,Net.all,filter_union]
  have h := card_union_le ((base n).filter ρ.Live) (P.gates.filter ρ.Live)
  have hi := card_live_inputs ρ
  omega

theorem charges (ρ : Slice n r) (P : Scheme D) :
    ρ.hidden.card + (∑ z ∈ P.gates, toll ρ P z) + losses ρ P ≤ r + ∑ x ∈ liveSet ρ P, P.excess x := by
  have hs := sum_congr (s₁:=P.gates) (s₂:=P.gates) rfl (fun z hz => gate_charge ρ hz)
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← Net.sum_degrees] at hs
  change _ + (P.gates.filter ρ.Live).card + _ = _ at hs
  have ht := sum_le_sum (s:=liveSet ρ P)
    (fun x _ => show P.degree x ≤ 1 + P.excess x by unfold Net.excess; omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at ht
  have hc := card_live ρ P
  unfold losses
  omega

theorem live_cold (ρ : Slice n r) (P : Scheme D) :
    (∑ x ∈ liveSet ρ P, P.excess x) + (∑ x ∈ coldSet ρ P, P.excess x) =
      ∑ x ∈ P.all, P.excess x := by
  have hl : liveSet ρ P = P.all.filter (fun x => ¬ ρ.Cold x) := by
    ext x; simp [liveSet,Slice.Live]
  rw [add_comm,hl]
  exact sum_filter_add_sum_filter_not P.all ρ.Cold P.excess

theorem compression (ρ : Slice n r) (ht : P.Used f)
    (hd : ∀ s, ρ.dark s → f (ρ.map s) = false) (ha : ∃ s, f (ρ.map s) = true) :
    ∃ v, Fits (f ∘ ρ.map) ρ.dark v ∧
      ∃ Q : Scheme (n:=r) (fun _ => False), Q.Trimmed v ∧
        Q.gates.card + 1 + losses ρ P ≤ r + ∑ x ∈ liveSet ρ P, P.excess x ∧
        Q.gates.card + n + (∑ x ∈ coldSet ρ P, P.excess x) + losses ρ P ≤ r + P.gates.card := by
  obtain ⟨v,hv,Q,hQ,hb⟩ := detector ρ ht.toTrimmed hd ha
  have h := charges ρ P
  have hc := live_cold ρ P
  have hbudget := ht.budget
  rw [base_card] at hbudget
  exact ⟨v,hv,Q,hQ,by omega,by omega⟩

end QGCT.Gap.PairTests
