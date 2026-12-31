module

public import QGCT.Gap.Deficit
public import QGCT.Gap.InversionPeriod

/-!
# A sharp gate-budget obstruction for inversion prices

If 0<t<B then an integer price charging only NOT attains the precise
batch rate at gate budget b exactly when B divides b. The reduced
denominator B/gcd(B,t) of the rate can be much smaller.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n h b c : ℕ} {p : SubmodPrice n b} {S T U V : Pool n}
  {r : BitString n → ℕ} {A : Finset ℕ}

theorem NotOnly.run (hp : NotOnly p) (hb : 0 < b)
    (hu : Run (inversionRules n) {S} {T} c) :
    p.value T ≤ p.value S + c*b := by
  have hh := hu.sound (hp.feasible hb)
  have he : 0 < (b : ℚ) := by exact_mod_cast hb
  rw [load_single,load_single,score,score,div_le_iff₀ he,add_mul,div_mul_cancel₀ _ he.ne'] at hh
  exact_mod_cast hh

theorem NotOnly.pair (hp : NotOnly p) (hb : 0 < b)
    (hu : Run (inversionRules n) ({S}+{T}) ({U}+{V}) 0) :
    p.value U + p.value V ≤ p.value S + p.value T := by
  have hh := hu.sound (hp.feasible hb)
  have he : 0 < (b : ℚ) := by exact_mod_cast hb
  simp only [load_add,load_single,score,Nat.cast_zero,add_zero,← add_div] at hh
  exact_mod_cast (div_le_div_iff_of_pos_right he).mp hh

def lossOfCuts (p : SubmodPrice n b) (r : BitString n → ℕ) (A : Finset ℕ) :=
  p.value (carry r ∅) - p.value (carry r A)

theorem carry_le (p : SubmodPrice n b) (r : BitString n → ℕ) (A : Finset ℕ) :
    p.value (carry r A) ≤ p.value (carry r ∅) := by
  apply p.mono
  intro f hf x y hx hy
  exact hf x y hx (Or.inl (by simpa using hy))

theorem loss_deficit (h : ℕ) (hp : NotOnly p) (hb : 0 < b) (hm : Monotone r) :
    Deficit (evenCuts h) (lossOfCuts p r) := by
  refine ⟨Nat.sub_self _,?_⟩
  intro A ha B _
  have hu : Run (inversionRules n) ({carry r A} + {carry r B})
      ({carry r (A ∩ B)} + {carry r (A ∪ B)}) 0 := by
    simp only [carry,coe_inter,coe_union]
    exact exchange_holes hm (even_mem ha)
  have hh := hp.pair hb hu
  have ha' := carry_le p r A
  have hb' := carry_le p r B
  unfold lossOfCuts
  omega

theorem loss_full (h : ℕ) (hp : NotOnly p) (hb : 0 < b) (hm : Monotone r) :
    lossOfCuts p r (evenCuts h) ≤ b := by
  have ht : RankFits r (carry r ∅) := fun x y hxy he f hf => hf x y hxy (Or.inl he)
  obtain ⟨c,hc,hu⟩ := finish_holes hm ht (even_mem (show evenCuts h ⊆ evenCuts h by rfl))
  have hh : p.value (carry r ∅) ≤ p.value (carry r (evenCuts h)) + b :=
    (hp.run hb hu).trans (Nat.add_le_add_left ((Nat.mul_le_mul_right _ hc).trans (one_mul _).le) _)
  unfold lossOfCuts
  omega

theorem loss_lower (hp : NotOnly p) (hb : 0 < b) (hm : Monotone r)
    (hr : ∀ x, r x ≤ h) (ht : RankFits r S)
    (he : (level h*slots h + excess h)*b ≤ p.value S * slots h)
    (ha : A ⊆ evenCuts h) (hc : A.card = excess h) :
    excess h * b ≤ slots h * lossOfCuts p r A := by
  have hs : S ⊆ carry r ∅ := by
    intro f hf x y hx hy
    exact ht x y hx (by simpa using hy) f hf
  obtain ⟨c,hc',hu⟩ := prepare_carry hm hr ha hc
  have hv : p.value (carry r A) ≤ level h * b := by
    have hh := hp.run hb hu
    have hz : p.value ∅ = 0 :=
      Nat.eq_zero_of_le_zero ((p.mono (Set.empty_subset _)).trans p.free.le)
    rw [hz,zero_add] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hc')
  rw [lossOfCuts,Nat.mul_sub]
  apply Nat.le_sub_of_add_le
  linarith only [he,Nat.mul_le_mul_left (slots h) hv,Nat.mul_le_mul_left (slots h) (p.mono hs)]

def Achieves (S : Pool n) (p : SubmodPrice n b) : Prop :=
  NotOnly p ∧ (p.value S : ℝ) / b = rate (inversionRules n) ∅ S

theorem Achieves.units (heq : decrease (panel S) = h) (hb : 0 < b) :
    Achieves S p ↔ NotOnly p ∧ p.value S * slots h = (level h*slots h + excess h)*b := by
  rw [Achieves,inversion_rate_formula heq,
    div_eq_div_iff (Nat.cast_pos.mpr hb).ne' (Nat.cast_pos.mpr (slots_pos h)).ne']
  norm_cast

theorem budget_dvd (heq : decrease (panel S) = h) (ht : 0 < excess h)
    (hl : excess h < slots h) (hb : 0 < b) (hp : Achieves S p) : slots h ∣ b := by
  let r := decreaseTo (panel S)
  have hr := isDescentRank_decreaseTo (panel S)
  have hm : Monotone r := fun _ _ h => hr.monotone h
  have hs : RankFits r S := fun _ _ hxy he => panel_le.mp (hr.preserves_eq hxy he)
  have hu (x) : r x ≤ h := (decreaseTo_le_decrease _ x).trans heq.le
  have he := (Achieves.units heq hb).mp hp
  rw [← even_card h]
  apply (loss_deficit h he.1 hb hm).rigidity ht (by rwa [even_card]) (loss_full h he.1 hb hm)
  intro U ha hc
  rw [even_card]
  exact loss_lower he.1 hb hm hu hs he.2.ge ha hc

def scalePrice (p : SubmodPrice n b) (j : ℕ) : SubmodPrice n (b*j) where
  value S := p.value S * j
  mono _ _ h := Nat.mul_le_mul_right _ (p.mono h)
  free := by rw [p.free,zero_mul]
  submod S T := by simpa only [add_mul] using Nat.mul_le_mul_right j (p.submod S T)
  step S o v hv := by simpa only [add_mul] using Nat.mul_le_mul_right j (p.step S o v hv)

theorem NotOnly.scale (hp : NotOnly p) (j : ℕ) : NotOnly (scalePrice p j) := by
  intro S o v hv
  simpa only [scalePrice,add_mul,mul_assoc] using Nat.mul_le_mul_right j (hp S o v hv)

theorem inversion_budget (heq : decrease (panel S) = h) (ht : 0 < excess h)
    (hl : excess h < slots h) (hb : 0 < b) :
    (∃ p : SubmodPrice n b, Achieves S p) ↔ slots h ∣ b := by
  constructor
  · rintro ⟨p,hp⟩
    exact budget_dvd heq ht hl hb hp
  rintro ⟨j,rfl⟩
  obtain ⟨p,hp,he⟩ := capped_certificate heq
  refine ⟨scalePrice p j,(Achieves.units heq hb).mpr ⟨hp.scale j,?_⟩⟩
  simp only [scalePrice,he]
  ring

end QGCT.Gap.Slices
