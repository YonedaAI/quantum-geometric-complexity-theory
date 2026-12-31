module

public import QGCT.Quantum.SatEntropyDigits

/-!
# The square-root correction in the number of distinct SAT supports

Inclusion of supports forces equality of all the payloads, including
the final long payload that absorbs the unused length. A short fixed
suffix makes every sufficiently large length available.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function
open Cslib Cslib.Circuits.Boolean Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open QGCT.Quantum.SatRoute QGCT.Quantum.SatRobust
open scoped Classical

namespace QGCT.Quantum.SatEntropy

variable {d L M n i j k p q : ℕ}

lemma name_mem {v a m : ℕ} {z : Label k d} (hv : 2 ≤ v) :
    v ∈ (assembly a m z).vars ↔
      (∃ i, v = loVal (z.1 i) ∨ v = hiVal (z.1 i)) ∨ v = value z.2 := by
  rw [CNF.mem_vars]
  constructor
  · rintro ⟨c,hc,b,h⟩
    rcases row_mem.mp hc with (⟨i,rfl|rfl⟩|rfl)|hm
    · exact .inl ⟨i,.inl (Prod.mk.inj (List.mem_singleton.mp h)).1⟩
    · exact .inl ⟨i,.inr (Prod.mk.inj (List.mem_singleton.mp h)).1⟩
    · exact .inr (Prod.mk.inj (List.mem_singleton.mp h)).1
    simp only [padding,List.mem_append,List.mem_replicate] at hm
    rcases hm with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp at h <;> omega
  rintro (⟨i,rfl|rfl⟩|rfl)
  · exact ⟨_,row_mem.mpr (.inl (.inl ⟨i,.inl rfl⟩)),true,by simp⟩
  · exact ⟨_,row_mem.mpr (.inl (.inl ⟨i,.inr rfl⟩)),true,by simp⟩
  · exact ⟨_,row_mem.mpr (.inl (.inr rfl)),true,by simp⟩

lemma tail_disjoint (hd : 256*k < d) (z : Label k d) (i : Fin k) (u : Key d) :
    ¬ (value u = loVal (z.1 i) ∨ value u = hiVal (z.1 i)) := by
  rintro (h|h)
  · have hv := value_len h
    unfold loLen at hv
    omega
  have hv := value_len h
  unfold hiLen at hv
  omega

lemma assembly_unique {a m : ℕ} (hd : 256*k < d) (z w : Label k d)
    (hs : ∀ v ∈ (assembly a m z).vars, v ∈ (assembly a m w).vars) :
    z=w := by
  apply Prod.ext
  · funext i
    have hl : 2 ≤ loVal (z.1 i) := value_large (by unfold loLen;omega) _
    have hh : 2 ≤ hiVal (z.1 i) := value_large (by unfold hiLen;omega) _
    apply digit_inj
    · rcases (name_mem hl).mp (hs _ ((name_mem hl).mpr (.inl ⟨i,.inl rfl⟩))) with
        ⟨j,h|h⟩|h
      · have he : i=j := Fin.ext (digit_index (.inl h))
        subst j
        exact h
      · exact (digit_disjoint _ _ h).elim
      · exact (tail_disjoint hd z i w.2 (.inl h.symm)).elim
    · rcases (name_mem hh).mp (hs _ ((name_mem hh).mpr (.inl ⟨i,.inr rfl⟩))) with
        ⟨j,h|h⟩|h
      · exact (digit_disjoint _ _ h.symm).elim
      · have he : i=j := Fin.ext (digit_index (.inr h))
        subst j
        exact h
      · exact (tail_disjoint hd z i w.2 (.inr h.symm)).elim
  have hv := value_large (by omega : 1 ≤ d) z.2
  rcases (name_mem hv).mp (hs _ ((name_mem hv).mpr (.inr rfl))) with ⟨i,h⟩|h
  · exact (tail_disjoint hd w i z.2 h).elim
  exact value_inj h

lemma asBits (l : List Bool) (he : l.length = L) : ∃ x : BitString L, List.ofFn x = l := by
  subst L
  exact ⟨l.get,List.ofFn_get _⟩

lemma assembly_lower (hd : 256*k < d)
    (hb : 2048*k^2+46*k+(8*d+19)+190 ≤ L) :
    2^(256*k^2+8*k+d) ≤ maximum L := by
  obtain ⟨a,m,hp⟩ := available
    (show 190 ≤ L - (2048*k^2+46*k+(8*d+19)) by omega)
  have hw (z : Label k d) :
      ∃ x : BitString L, List.ofFn x = encCNF (assembly a m z) :=
    asBits _ (by rw [assembly_cost,hp];omega)
  choose e he using hw
  have hi (z w : Label k d) (hs : SatRobust.support (e z) ⊆ SatRobust.support (e w)) : z=w := by
    apply assembly_unique (a:=a) (m:=m) hd
    rw [SatRobust.support,SatRobust.support,he,he,cnfDecoder.decode_enc,
      cnfDecoder.decode_enc] at hs
    exact fun v hv => hs hv
  have hinj : Injective e := fun z w h => hi z w (by rw [h])
  rw [← label_card]
  have hc : Fintype.card (Label k d) = (univ.image e).card := by
    rw [card_image_of_injective _ hinj,card_univ]
  rw [hc]
  refine certified ?_ ?_
  · intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    have hu := assembly_positive a m z
    exact mem_filter.mpr ⟨mem_univ _,⟨_,he z,hu.1⟩,(exact_sat (he z)).mpr hu.2⟩
  intro x hx y hy hs
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  obtain ⟨w,_,rfl⟩ := mem_image.mp hy
  exact congrArg e (hi z w hs)

/-- The entropy saved by encoding the split of payload lengths in each
pair is seven bits, against 38 bits of overhead at rate 1/8. -/
theorem packed (hL : 2116 ≤ L) :
    2^(L + 18*(Nat.sqrt L / 46)) ≤ 2^234 * (maximum L)^8 := by
  let k := Nat.sqrt L / 46 - 1
  have hk : Nat.sqrt L / 46 = k+1 := by
    have hs : 46 ≤ Nat.sqrt L := Nat.le_sqrt.mpr hL
    unfold k
    omega
  have hc : 2048*k^2 + 46*k + (8*(256*k+1)+19)+190 ≤ L := by
    have hs : 46*(k+1) ≤ Nat.sqrt L := by omega
    nlinarith only [Nat.sqrt_le L, Nat.mul_le_mul hs hs]
  let d := (L-(2048*k^2+46*k)-209)/8
  have hl := assembly_lower (show 256*k < d by unfold d;omega)
    (show 2048*k^2+46*k+(8*d+19)+190 ≤ L by unfold d;omega)
  have hh : L + 18*(Nat.sqrt L / 46) ≤ 234+(256*k^2+8*k+d)*8 := by unfold d;omega
  calc
    _ ≤ 2^(234+(256*k^2+8*k+d)*8) := Nat.pow_le_pow_right (by decide) hh
    _ = 2^234 * (2^(256*k^2+8*k+d))^8 := by rw [pow_add,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)

/-- Explicit bounds for the second-order term. They hold for any
value between the width on satisfiable unit inputs and the entire
decoded support universe, which includes malformed inputs. -/
theorem correction (hL : 2116 ≤ L) (hl : maximum L ≤ n) (hu : n ≤ count L) :
    L/8 + (9/184) * Real.sqrt L - 63/2 ≤ Real.logb 2 n ∧
    Real.logb 2 n ≤ L/8 + (1+2*Real.sqrt (L/8)) / Real.log 2 := by
  have hp : 0 < (n:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by positivity) ((maximum_lower (by omega : 512 ≤ L)).trans hl)
  have he : (2:ℝ)^(L+18*(Nat.sqrt L/46)) ≤ (2:ℝ)^234*(n:ℝ)^8 := by
    exact_mod_cast (packed hL).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
  have hc := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) he
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,Real.logb_pow,
    Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at hc
  push_cast at hc
  have hs : Real.sqrt L < (Nat.sqrt L : ℝ)+1 := by
    rw [Real.sqrt_lt' (by positivity),sq]
    exact_mod_cast Nat.lt_succ_sqrt L
  have hd : (Nat.sqrt L : ℝ)+1 ≤ 46*((Nat.sqrt L/46:ℕ):ℝ)+46 := by
    exact_mod_cast (by omega : Nat.sqrt L+1 ≤ 46*(Nat.sqrt L/46)+46)
  constructor
  · linarith only [hc,hs,hd]
  have hb := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp
    ((show (n:ℝ) ≤ count L by exact_mod_cast hu).trans (bound (by omega)))
  refine hb.trans ?_
  rw [Real.logb,Real.log_exp]
  have hm := Real.log_pos (by norm_num : (1:ℝ) < 2)
  field_simp
  exact le_of_eq (by ring)

open Asymptotics

/-- The correction is genuinely of square-root order already
for incomparable supports of positive unit inputs. -/
theorem correction_order (f : ℕ → ℕ) (hl : ∀ L, maximum L ≤ f L) (hu : ∀ L, f L ≤ count L) :
    (fun L : ℕ => Real.logb 2 (f L) - L/8) =Θ[atTop] (fun L => Real.sqrt L) := by
  have ht : Tendsto (fun L : ℕ => Real.sqrt L) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h : ∀ᶠ L : ℕ in atTop,
      (9/368)*Real.sqrt L ≤ Real.logb 2 (f L)-L/8 ∧
      Real.logb 2 (f L)-L/8 ≤ (3/Real.log 2)*Real.sqrt L := by
    filter_upwards [eventually_ge_atTop 2116,ht.eventually (eventually_ge_atTop 1288)] with L hL hs
    obtain ⟨he,hp⟩ := correction hL (hl L) (hu L)
    refine ⟨by linarith only [hs,he],?_⟩
    have hh : Real.sqrt (L/8) ≤ Real.sqrt L :=
      Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α:=ℝ) L])
    have hm := Real.log_pos (by norm_num : (1:ℝ) < 2)
    rw [div_mul_eq_mul_div]
    refine (sub_le_iff_le_add.mpr (hp.trans (le_of_eq (add_comm _ _)))).trans ?_
    apply div_le_div_of_nonneg_right _ hm.le
    linarith only [hh,hs]
  constructor
  · apply IsBigO.of_bound (3/Real.log 2)
    filter_upwards [h] with L he
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (le_trans (by positivity) he.1)]
    exact he.2
  apply IsBigO.of_bound (368/9)
  filter_upwards [h] with L he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (le_trans (by positivity) he.1)]
  linarith only [he.1]

theorem maximum_correction :
    (fun L : ℕ => Real.logb 2 (maximum L)-L/8) =Θ[atTop] (fun L => Real.sqrt L) :=
  correction_order _ (fun _ => le_rfl) (fun L => (maximum_le L).trans (yes_le L))

theorem count_correction :
    (fun L : ℕ => Real.logb 2 (count L)-L/8) =Θ[atTop] (fun L => Real.sqrt L) :=
  correction_order _ (fun L => (maximum_le L).trans (yes_le L)) (fun _ => le_rfl)

end QGCT.Quantum.SatEntropy
