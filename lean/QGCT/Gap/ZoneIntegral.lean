module

public import QGCT.Gap.ZoneTable
public import QGCT.Gap.ZonePrecision

/-!
# Finite certificates with small integer entries

For a positive integer threshold b, use k = 2 b. Every certificate
uses one integer from zero to 16 b^4 per retained state. Each
inequality compares two sums of at most two entries, with at most
one fixed integer gate budget on the right.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

open Round (budget level)

abbrev Label (b k : ℕ) := Fin (level b k + 1)

def units (w : D → Label b k) (S : Pool n) :=
  if h : S ∈ D then (w ⟨S,h⟩).val else 0

def mass (w : D → Label b k) (Z : Multiset (Pool n)) := (Z.map (units w)).sum

def Legal (w : D → Label b k) := ∀ m ∈ moves D,
  mass w m.give ≤ mass w m.take + m.cost * budget b k

def normalized (w : D → Label b k) (S : Pool n) : ℚ := (units w S:ℚ)/budget b k

theorem mass_eq (w : D → Label b k) (Z : Multiset (Pool n)) :
    load (normalized w) Z = (mass w Z:ℚ)/budget b k := by
  induction Z using Multiset.induction_on with
  | empty => simp [mass]
  | cons a Z ih =>
    rw [← Multiset.singleton_add,load_add,load_single,ih,normalized,← add_div]
    simp [mass]

theorem legal_iff (w : D → Label b k) (hb : 0 < b) (hk : 0 < k) :
    Legal w ↔ Feasible (moves D) (normalized w) := by
  have hh : (0:ℚ) < budget b k := Nat.cast_pos.mpr (Round.positive hb hk)
  unfold Legal Feasible
  apply forall_congr'
  intro m
  apply forall_congr'
  intro _
  rw [mass_eq,mass_eq,div_le_iff₀ hh,add_mul,div_mul_cancel₀ _ hh.ne']
  norm_cast

def Certificate (D : Set (Pool n)) (b k : ℕ) (T : Pool n) :=
  T ∉ D ∨ ∃ w : D → Label b k, Legal w ∧ units w ∅ = 0 ∧ units w T = level b k

theorem Down.encode (h : Down D) (hb : 0 < b) (hk : 0 < k)
    (P : SubmodPrice n (budget b k)) (hp : ∀ S, P.value S ≤ level b k) :
    ∃ w : D → Label b k, Legal w ∧ units w ∅ = 0 ∧ ∀ S ∈ D, units w S = P.value S := by
  let w : D → Label b k := fun S => ⟨P.value S.val,Nat.lt_succ_of_le (hp S.val)⟩
  have he (S : Pool n) (hs : S ∈ D) : units w S = P.value S := by
    rw [units,dite_eq_left hs]
  refine ⟨w,(legal_iff w hb hk).mpr ?_,?_,he⟩
  · have hh : normalized w = read (table D (score P)) := by
      ext S
      by_cases hs : S ∈ D
      · rw [agrees hs,normalized,he _ hs,score]
      simp [normalized,units,read,hs]
    rw [hh]
    exact feasible_table (fun m hm => score_feasible P (Round.positive hb hk) m (genuine D hm))
  rw [he _ h.empty]
  exact Nat.eq_zero_of_le_zero ((P.mono (Set.empty_subset _)).trans P.free.le)

theorem Down.cover (h : Down D) (hb : 0 < b) (hk : 0 < k)
    (ht : (b:ℝ) ≤ maximumPrice T) : Certificate D b k T := by
  by_cases he : T ∈ D
  · obtain ⟨P,hp,hl⟩ := Round.attained ht k
    obtain ⟨w,hw,h₀,hu⟩ := h.encode hb hk P hp
    exact .inr ⟨w,hw,h₀,(hu T he).trans hl⟩
  exact .inl he

theorem level_ratio (hb : 0 < b) (hk : 0 < k) :
    (level b k:ℝ)/budget b k = (k:ℝ)/(k+1)*b := by
  have he : (Round.scale b k:ℝ)*(k+1) = budget b k*(k:ℝ) := by
    exact_mod_cast Round.scale_eq b k
  rw [Round.level_eq,Nat.cast_mul,mul_div_right_comm]
  congr 1
  rw [div_eq_div_iff (Nat.cast_pos.mpr (Round.positive hb hk)).ne' (by positivity),he,mul_comm]

theorem Region.fraction (h : Region D (threshold k b) q) (hb : 0 < b) (hk : 0 < k)
    (ht : Certificate D b k T) :
    ((k:ℝ)/(k+1))^2 * b ≤ maximumPrice T := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hh : ((k:ℝ)/(k+1))^2 * b ≤ b :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith)))
  rcases ht with he|⟨w,hw,h₀,hu⟩
  · apply hh.trans
    by_contra! hl
    apply he
    apply h.target (show (0:ℚ) ≤ k by positivity)
    simpa only [Rat.cast_natCast,Nat.cast_succ] using margin k hl.le
  apply h.certify ((legal_iff w hb hk).mp hw) T _ hh
  rw [ratio,normalized,normalized,h₀,Nat.cast_zero,zero_div,sub_zero,hu,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,level_ratio hb hk,Nat.cast_succ]
  apply le_trans _ (le_add_of_nonneg_left (h.nonnegative T))
  apply le_of_eq
  field_simp

theorem Region.integer (h : Region D (threshold (2*b) b) q) (hb : 0 < b)
    (ht : Certificate D b (2*b) T) : b ≤ poolCost T := by
  by_contra! hl
  have hu := (h.fraction hb (by positivity) ht).trans (maximum_le_cost T)
  push_cast at hu
  have hv : (poolCost T:ℝ)+1 ≤ b := by exact_mod_cast hl
  have hw : (0:ℝ) < 2*b+1 := by positivity
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu
  have hm := mul_le_mul_of_nonneg_right hv (sq_nonneg ((2:ℝ)*b+1))
  linarith only [hu,hm,Nat.cast_nonneg b (α:=ℝ)]

theorem compact (n : ℕ) (hb : 0 < b) :
    ∃ D : Set (Pool n), Nat.card D ≤ 2^stateBits n (2*b) b ∧
      (moves D).card ≤ 3 * (2^stateBits n (2*b) b)^2 ∧
      (∀ S ∈ D, (Balance.paid S).card < 2*(threshold (2*b) b+1)) ∧
      ∀ T : Pool n, ((b:ℝ) ≤ maximumPrice T → Certificate D b (2*b) T) ∧
        (Certificate D b (2*b) T → b ≤ poolCost T) := by
  obtain ⟨D,q,h⟩ := region n (show 0 < threshold (2*b) b by unfold threshold; positivity)
  exact ⟨D,h.card,(moves_card D).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.card _)),
    h.small,fun _ => ⟨h.toDown.cover hb (by positivity),h.integer hb⟩⟩

theorem label_card (b : ℕ) : Fintype.card (Label b (2*b)) = 16*b^4+1 := by
  unfold Label level Round.span
  rw [Fintype.card_fin]
  ring

end QGCT.Gap.Library.Zone
