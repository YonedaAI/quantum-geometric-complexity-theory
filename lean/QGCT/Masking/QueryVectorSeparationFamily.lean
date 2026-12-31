module

public import QGCT.Masking.QueryVectorReferenceTests

/-!
# Extra pair tests of the same cardinality fit with a single additional bit
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {r : ℕ} {E : Encoder n j} {U V : Payload j}
    {π σ : BooleanFunction j} {T : Fin (m+1) → Payload j}
set_option synthInstance.maxSize 1024

theorem count_mono {a b c d : ℕ} (ha : a≤b) (hc : c≤d) :
    classExponent a c ≤ classExponent b d := by
  unfold classExponent
  have ht := Nat.log_mono_right (b:=2) (show 4*(c+1)+a≤4*(d+1)+b by omega)
  gcongr

theorem reference_le (hj : j≤n) : referenceCost n j k ≤ conflictCost n j k := by
  have hc := count_mono (show j≤j+j by omega) (show k≤k+4*j by omega)
  have ht := count_mono hj (show k≤k from le_rfl)
  have hr : (n+k)*n ≤ Cube.cost (j+(j+(n+k))) := by
    apply le_trans (b:=(j+(j+(n+k)))*(j+(j+(n+k))))
    · exact Nat.mul_le_mul (by omega) (by omega)
    unfold Cube.cost
    omega
  unfold referenceCost conflictCost frameCost challengeCost
  omega

variable {I : Type*} [Fintype I] {φ : BitString j → BitString n}
    {P : Payload j → I → BitString j → BitString j → Prop}

/-- Additional tests may depend arbitrarily on the earlier member of the pair. -/
structure Supplement (φ : BitString j → BitString n) (k r : ℕ)
    (P : Payload j → I → BitString j → BitString j → Prop)
    (T : Fin (m+1) → Payload j)  : Prop extends Ladder φ k r T where
  extra : ∀ a b, b<a → ∀ i, r < exceptions (P (T b) i) (T a)

theorem extra_step (φ : BitString j → BitString n) (hj : 0<j)
    (hr : r≤2^j) (hl : 2^j≤2^l*r)
    (hP : ∀ V i, Half (P V i)) (hI : Fintype.card I ≤ 2^conflictCost n j k)
    (hb : d + (conflictCost n j k + 1) + (l+2)*r < 2^j)
    (hm : m≤2^d) (T : Fin m → Payload j) :
    ∃ U, ∀ i, (Clear φ k r U (T i) ∧ Strong φ k r U (T i)) ∧
      ∀ z, r < exceptions (P (T i) z) U := by
  let R := fun i => danger φ k r (T i) ∪ univ.biUnion fun z => near (P (T i) z) r
  have hc (i) : #(R i) ≤ 2^(conflictCost n j k + 1 + ((j-1)*2^j+(l+2)*r)) := by
    have hx := (many_near _ (hP (T i)) hr hl).trans (Nat.mul_le_mul_right _ hI)
    rw [← pow_add] at hx
    apply ((card_union_le ..).trans (Nat.add_le_add (danger_bound φ k (T i) hr hl) hx)).trans
    rw [← mul_two,← pow_succ]
    exact le_of_eq (by congr 1;omega)
  have hs : #(univ.biUnion R) < #(univ : Finset (Payload j)) := by
    apply lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum (fun i _ => hc i)))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hm)
    rw [← pow_add,card_univ]
    change _ < Fintype.card (BitString j → BitString j)
    rw [Fintype.card_fun,rows,← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    rw [show j*2^j = (j-1)*2^j + 2^j from by
      rw [← Nat.succ_mul,show (j-1).succ=j by omega]]
    omega
  obtain ⟨U,_,hU⟩ := exists_mem_notMem_of_card_lt_card hs
  refine ⟨U,fun i => ?_⟩
  have hu : U ∉ R i := fun h => hU (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  refine ⟨safe_of_not_danger (fun h => hu (mem_union_left _ h)),fun z => ?_⟩
  by_contra! he
  exact hu (mem_union_right _ (mem_biUnion.mpr ⟨z,mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩))

theorem supplement (φ : BitString j → BitString n) (hj : 0<j)
    (hr : r≤2^j) (hl : 2^j≤2^l*r)
    (hP : ∀ V i, Half (P V i)) (hI : Fintype.card I ≤ 2^conflictCost n j k)
    (hb : d + (conflictCost n j k + 1) + (l+2)*r < 2^j)
    (hm : m≤2^d) : ∃ T : Fin (m+1) → Payload j, Supplement φ k r P T := by
  induction m with
  | zero =>
    exact ⟨fun _ => blank j j,⟨rfl,fun _ _ h => by omega⟩,fun _ _ h => by omega⟩
  | succ m ih =>
    obtain ⟨T,hT⟩ := ih (by omega)
    obtain ⟨U,hU⟩ := extra_step φ hj hr hl hP hI hb hm T
    let Z := Fin.snoc (α:=fun _ => Payload j) T U
    have hz (a b : Fin (m+2)) (he : b<a) :
        (Clear φ k r (Z a) (Z b) ∧ Strong φ k r (Z a) (Z b)) ∧
          ∀ z, r < exceptions (P (Z b) z) (Z a) := by
      cases b using Fin.lastCases with
      | last => exact ((Fin.le_last a).not_gt he).elim
      | cast b =>
        cases a using Fin.lastCases with
        | last => simpa [Z] using hU b
        | cast a =>
          have ht : b<a := by simpa using he
          simpa [Z] using And.intro (hT.next a b ht) (hT.extra a b ht)
    refine ⟨Z,⟨?_,fun a b ha => (hz a b ha).1⟩,fun a b ha => (hz a b ha).2⟩
    change Fin.snoc (α:=fun _ => Payload j) T U (Fin.castSucc (0 : Fin (m+1))) = _
    rw [Fin.snoc_castSucc,hT.first]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
