module

public import QGCT.Gap.Margins
public import QGCT.Gap.WitnessPrice

/-!
# Integral packing dual at every gate budget for three-input disjunctions

Every price on a requested set of triples is dominated there
by an explicit pair-capacity price at the same integer budget.
This also characterizes which separate nonnegative amounts can
be charged simultaneously on all subfamilies.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}

open Library.Margins

theorem family_eq (F : Family n) : bundle target F = outputs F := rfl

theorem cluster_bound (p : SubmodPrice n b) (D : Pair n) (hd : ∀ T ∈ F, Hit T D) :
    p.value (outputs F) ≤ b + F.card*b := by
  obtain ⟨U,hu,_,hv⟩ := gather_from ∅ D hd
  have hs : outputs F ⊆ U := by
    rintro _ ⟨T,ht,rfl⟩
    exact hv T ht
  have hc : poolCost (outputs F) ≤ 1 + F.card := ((optimalPrice n).mono hs).trans hu.bound
  exact (p.value_le _).trans ((Nat.mul_le_mul_right _ hc).trans (by rw [add_mul,one_mul]))

theorem pairLoad_eq (F : Family n) (w : Triple n → ℕ) (D : Pair n) :
    pairLoad F w D = ∑ T ∈ F.filter (fun t => Hit t D), w T := by
  rw [pairLoad,sum_filter]

theorem integral_packing_of_price (p : SubmodPrice n b) (F : Family n) :
    ∃ w, Capacity F b w ∧ p.value (outputs F) ≤ F.card*b + ∑ T ∈ F, w T := by
  obtain ⟨w,hu,hv⟩ := clip p target F (fun _ => b)
  rw [family_eq,sum_const,smul_eq_mul] at hu
  refine ⟨w,fun D => ?_,hu⟩
  let G := F.filter fun t => Hit t D
  obtain ⟨A,ha,he⟩ := hv G (filter_subset _ _)
  have hc := cluster_bound (F:=A) p D fun t ht => (mem_filter.mp (ha ht)).2
  rw [sum_const,smul_eq_mul,family_eq] at he
  rw [pairLoad_eq]
  change (∑ t ∈ G, w t) ≤ b
  omega

theorem Capacity.restrict (h : Capacity F b w) (ha : A ⊆ F) : Capacity A b w :=
  fun D => le_trans (sum_le_sum_of_subset ha) (h D)

theorem Capacity.subprice (h : Capacity F b w) (ha : A ⊆ F) (S : Pool n) :
    (h.restrict ha).price.value S ≤ h.price.value S := by
  change valuation A b w {S} ≤ valuation F b w {S}
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset ha)
  exact sum_le_sum_of_subset ha

theorem Capacity.pays (h : Capacity F b w) :
    Fits h.price target F (fun t => b + w t) := by
  intro A ha
  have hu := h.subprice ha (outputs A)
  rw [(h.restrict ha).price_value] at hu
  rwa [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm A.card b,family_eq]

theorem packing_price (p : SubmodPrice n b) (F : Family n) :
    ∃ (w : Triple n → ℕ) (h : Capacity F b w),
      p.value (outputs F) ≤ h.price.value (outputs F) := by
  obtain ⟨w,h,he⟩ := integral_packing_of_price p F
  exact ⟨w,h,by rwa [h.price_value,Nat.mul_comm b]⟩

theorem price_iff_pack (F : Family n) (b a : ℕ) :
    (∃ p : SubmodPrice n b, a ≤ p.value (outputs F)) ↔
      ∃ w : Triple n → ℕ, Capacity F b w ∧ a ≤ F.card*b + ∑ t ∈ F, w t := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨w,h,he⟩ := integral_packing_of_price p F
    exact ⟨w,h,hp.trans he⟩
  rintro ⟨w,h,he⟩
  exact ⟨h.price,by rwa [h.price_value,Nat.mul_comm b]⟩

theorem simultaneous_iff_pack (F : Family n) (b : ℕ) (d : Triple n → ℕ) :
    (∃ p : SubmodPrice n b, Fits p target F d) ↔ Capacity F b (fun t => d t - b) := by
  constructor
  · rintro ⟨p,hp⟩ D
    let G := F.filter fun t => Hit t D
    let A := G.filter fun t => b < d t
    have ha : A ⊆ G := filter_subset _ _
    have hg : G ⊆ F := filter_subset _ _
    have hc := cluster_bound (F:=A) p D fun t ht => (mem_filter.mp (ha ht)).2
    have hd := hp A (ha.trans hg)
    have ht : ∑ t ∈ A, (d t - b) = ∑ t ∈ G, (d t - b) := by
      refine sum_subset ha fun t hu hn => ?_
      exact Nat.sub_eq_zero_of_le (le_of_not_gt fun hh => hn (mem_filter.mpr ⟨hu,hh⟩))
    have he : (∑ t ∈ A, (d t - b)) + A.card*b = ∑ t ∈ A, d t := by
      rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
      exact sum_congr rfl fun t hu => Nat.sub_add_cancel (mem_filter.mp hu).2.le
    rw [family_eq] at hd
    rw [pairLoad_eq]
    change (∑ t ∈ G, (d t-b)) ≤ b
    omega
  intro h
  refine ⟨h.price,fun A ha => le_trans ?_ (h.pays A ha)⟩
  exact sum_le_sum fun t _ => by omega

end QGCT.Gap.Cover
