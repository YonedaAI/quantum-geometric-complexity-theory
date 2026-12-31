module

public import QGCT.Gap.ZoneExact

/-!
# Counting small pools and bounding the number of non-input wires

Use the repaired code itself to price pools. Its cap forces all
states in a strict sublevel to be small. The code counts the paid
part of a pool directly. The input part costs at most n more bits.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

open Balance

def tags (S : Pool n) : Fin n → Bool := fun i => decide ((fun x => x i) ∈ S)

theorem tags_inj (hp : paid S = paid T) (ht : tags S = tags T) : S = T := by
  ext f
  by_cases hf : f ∈ inputs n
  · obtain ⟨i,rfl⟩ := hf
    simpa [tags] using congrFun ht i
  have hh : f ∈ paid S ↔ f ∈ paid T := by rw [hp]
  simpa [mem_paid,hf] using hh

theorem count {v : Tables n → ℕ} (hv : (univ.filter fun S => v S < s).card ≤ 2^s)
    (h : ∀ S ∈ D, v (paid S) < s) : Nat.card D ≤ 2^(s+n) := by
  let G := {S : Tables n // v S < s}
  let F : D → G × (Fin n → Bool) := fun S => (⟨paid S.val,h S.val S.property⟩, tags S.val)
  have hi : Function.Injective F := fun _ _ he => Subtype.ext (tags_inj
    (congrArg (fun z => z.1.val) he) (congrArg Prod.snd he))
  have hg : Fintype.card G ≤ 2^s := by unfold G; rw [Fintype.card_subtype]; exact hv
  refine (Nat.card_le_card_of_injective _ hi).trans ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,pow_add]
  exact Nat.mul_le_mul_right _ hg

def width (s : ℕ) := 2*(s+1)

def digit (n s : ℕ) := Nat.log 2 (width s + n) * 2 + 10

def exponent (n s : ℕ) := digit n s * (width s)^2 + n

theorem exponent_poly {K : ℕ → ℕ} (hk : PolynomiallyBounded K) :
    PolynomiallyBounded (fun n => exponent n (K n)) := by
  have hl : PolynomiallyBounded (fun n => digit n (K n)) := by
    have hm : PolynomiallyBounded (fun n => (width (K n)+n)*2+10) := by
      unfold width
      fun_prop
    apply hm.mono_of_le
    intro n
    unfold digit
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.log_le_self _ _)) _
  unfold exponent width
  fun_prop

theorem code_exists (n s : ℕ) : ∃ k : Tables n → ℕ,
    High Balance.moves (width s) (digit n s) (repair (width s) (digit n s) k) := by
  let B := 5*(width s+n)^2
  have hb : 1 ≤ B := by unfold B width; exact Nat.succ_le_of_lt (by positivity)
  have hm : width s ≤ B := by
    have hp : 0 < width s+n := by unfold width; positivity
    exact le_trans (Nat.le_add_right _ n)
      ((show width s+n ≤ (width s+n)^2 from by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hp).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
  let G := poolSystem (Balance.moves (n := n)) hb hm (fun s hs => branches s hs)
  have hl : 32*B ≤ 2^digit n s := by
    unfold B digit
    rw [← Nat.mul_assoc]
    exact Voting.class_branch _
  obtain ⟨k,hk⟩ := G.code_exists ∅ (by exact_mod_cast hb) (by exact_mod_cast hl :
    32*(B:ℝ) ≤ (2:ℝ)^digit n s)
  exact ⟨k,high_of_code _ _ _ _ hk⟩

theorem room (n s : ℕ) :
    s*(digit n s*(2*width s+1))+3 ≤ digit n s*(width s)^2 := by
  have hl : 1 ≤ digit n s := by unfold digit; omega
  have hr : 3 ≤ digit n s*(3*s+4) :=
    le_trans (by norm_num : 3 ≤ 1*(3*s+4)) (Nat.mul_le_mul_right _ hl)
  unfold width
  linarith only [hr]

structure FiniteWall (D : Set (Pool n)) (s : ℕ) (q : Pool n → ℚ) : Prop
    extends Wall D q s where
  card : Nat.card D ≤ 2^exponent n s
  small : ∀ S ∈ D, (paid S).card < width s

theorem finite_wall (n : ℕ) (hs : 0 < s) :
    ∃ D : Set (Pool n), ∃ q, FiniteWall D s q := by
  obtain ⟨k,hk⟩ := code_exists n s
  let v := repair (width s) (digit n s) k
  let b := digit n s*(2*width s+1)
  let p := hk.price
  let D := interior p (s*b)
  have hb : 0 < b := by unfold b digit; positivity
  have hval (S : Pool n) (he : S ∈ D) : v (paid S) < digit n s*(width s)^2 := by
    have h₀ : v ∅ ≤ 3 := hk.base
    change v (paid S) - v ∅ < s*b at he
    have hr : s*b+3 ≤ digit n s*(width s)^2 := room _ _
    omega
  have hw : Wall D (score p) s := by
    have hu := interior_wall p hb (Nat.mul_pos hs hb)
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)] at hu
    exact hu
  refine ⟨D,score p,hw,count (hk.few _ le_rfl) hval,?_⟩
  intro S he
  by_contra! hh
  exact (hval S he).ne (saturated hh)

end QGCT.Gap.Library.Zone
