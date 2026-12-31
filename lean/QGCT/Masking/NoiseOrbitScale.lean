module

public import QGCT.Masking.NoiseBall

/-!
# Polynomial error thresholds for readouts and few translates

The order can vanish or oscillate and has no upper bound. At zero
order the whole truth table is the error radius. At other orders it
is floor(ε·2^n/(4k)). Polynomial boundedness of this sequence exactly
characterizes recovery by translated readouts up to polynomially many
exceptions. With polynomially many distinct translates up to polynomial
edits, the same criterion governs both polynomial resource bounds.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter

namespace Noise

variable {F G : Tables} {T : ℕ → ℕ} {e : ℕ → ℝ}
  {P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop}

def FewRows (G : Tables) := PolynomiallyBounded (fun n => #(orbit (G n)))

def NearFewRows (G : Tables) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in atTop,
    ∃ u, #(orbit u) ≤ p n ∧ edits (G n) u ≤ p n

def Patch (Q : {n : ℕ} → BooleanFunction n → BooleanFunction n → Prop) (F G : Tables) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in atTop,
    ∃ u, Q u (G n) ∧ edits (F n) u ≤ p n

theorem FewRows.empty : FewRows emptyTable := by
  apply (show PolynomiallyBounded (fun _ : ℕ => 1) by fun_prop).mono_of_le
  intro n
  apply card_le_one.mpr
  intro f hf g hg
  obtain ⟨x,_,rfl⟩ := mem_image.mp hf
  obtain ⟨y,_,rfl⟩ := mem_image.mp hg
  rfl

theorem FewRows.near (h : FewRows G) : NearFewRows G :=
  ⟨_,h,Eventually.of_forall fun n => ⟨G n,le_rfl,by simp [edits]⟩⟩

theorem Patch.unsigned (h : Patch SignedReadout F G) : Patch Readout F G := by
  obtain ⟨p,hp,hh⟩ := h
  refine ⟨p,hp,?_⟩
  filter_upwards [hh] with n hn
  obtain ⟨u,hu,ht⟩ := hn
  exact ⟨u,hu.readout,ht⟩

theorem Patch.near (h : Patch Readout F G) (hg : FewRows G) : NearFewRows F := by
  obtain ⟨p,hp,hh⟩ := h
  unfold FewRows at hg
  refine ⟨fun n => p n + #(orbit (G n)),by fun_prop,?_⟩
  filter_upwards [hh] with n hn
  obtain ⟨u,hu,ht⟩ := hn
  exact ⟨u,hu.orbit_le.trans (Nat.le_add_left _ _),ht.trans (Nat.le_add_right _ _)⟩

theorem NearFewRows.poly (h : NearFewRows F) : PolynomiallyBounded (fun n => size (F n)) := by
  obtain ⟨p,hp,hh⟩ := h
  have hq : PolynomiallyBounded (fun n => 2 + n * (p n * 4) + p n * (2*n+2) + 5) := by fun_prop
  apply hq.mono
  filter_upwards [hh] with n hn
  obtain ⟨u,hu,ht⟩ := hn
  apply le_trans (edits_cost (F n) u)
  have hs := (orbit_cost u).trans
    (show _ ≤ 2 + n * (p n * 4) by gcongr)
  gcongr

/-- Either comparison, or any criterion between their conjunction and disjunction. -/
def InBand (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop)
    (T : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ f g,
    (TVClose f g (2*T n) (e n) ∧ EvenClose f g (T n) (e n) → P n f g) ∧
    (P n f g → TVClose f g (2*T n) (e n) ∨ EvenClose f g (T n) (e n))

theorem InBand.tv (T : ℕ → ℕ) (e : ℕ → ℝ) :
    InBand (fun n f g => TVClose f g (2*T n) (e n)) T e :=
  Eventually.of_forall fun _ _ _ => ⟨And.left,Or.inl⟩

theorem InBand.even (T : ℕ → ℕ) (e : ℕ → ℝ) :
    InBand (fun n f g => EvenClose f g (T n) (e n)) T e :=
  Eventually.of_forall fun _ _ _ => ⟨And.right,Or.inr⟩

variable (hp : InBand P T e) (he : Admissible e)
include hp he

theorem InBand.patch (hs : SparseScale T e) (h : ∀ᶠ n in atTop, P n (F n) (G n)) :
    Patch SignedReadout F G := by
  unfold SparseScale at hs
  refine ⟨fun n => 8 * radius n (T n) (e n) + 12,by fun_prop,?_⟩
  filter_upwards [hp,he,h] with n hn hε hfg
  obtain ⟨w,hw,hd⟩ := repair_near ((hn _ _).2 hfg) hε.1 hε.2 (G n)
  exact ⟨w,hw,by simpa [edits] using hd⟩

theorem InBand.near (hs : SparseScale T e) (h : ∀ᶠ n in atTop, P n (F n) (G n))
    (hg : NearFewRows G) : NearFewRows F := by
  obtain ⟨p,hm,hu⟩ := hg
  unfold SparseScale at hs
  refine ⟨fun n => 8 * radius n (T n) (e n) + 12 + 16 * p n,by fun_prop,?_⟩
  filter_upwards [hp,he,h,hu] with n hn hε hfg hg
  obtain ⟨u,hu,hed⟩ := hg
  obtain ⟨w,hw,hd⟩ := repair_near ((hn _ _).2 hfg) hε.1 hε.2 u
  exact ⟨w,hw.readout.orbit_le.trans (by omega),hd.trans (by omega)⟩

theorem InBand.necessary (G : Tables)
    (h : ∀ F : Tables, (∀ᶠ n in atTop, P n (F n) (G n)) →
      PolynomiallyBounded (fun n => batchSize (F n))) : SparseScale T e := by
  obtain ⟨F,hf,ht⟩ := ball_test G T he
  apply ht
  apply h
  filter_upwards [hp,hf] with n hn hfg
  exact (hn _ _).1 hfg.2

theorem InBand.patch_iff (hg : FewRows G) :
    (∀ F : Tables, (∀ᶠ n in atTop, P n (F n) (G n)) → Patch Readout F G) ↔ SparseScale T e :=
  ⟨fun h => hp.necessary he G (fun F hf => batch_poly_of_size ((h F hf).near hg).poly),
    fun hs _ hf => (hp.patch he hs hf).unsigned⟩

theorem InBand.signed_iff (hg : FewRows G) :
    (∀ F : Tables, (∀ᶠ n in atTop, P n (F n) (G n)) → Patch SignedReadout F G) ↔
      SparseScale T e :=
  ⟨fun h => (hp.patch_iff he hg).mp fun F hf => (h F hf).unsigned,fun hs _ => hp.patch he hs⟩

theorem InBand.near_iff (hg : NearFewRows G) :
    (∀ F : Tables, (∀ᶠ n in atTop, P n (F n) (G n)) → NearFewRows F) ↔ SparseScale T e :=
  ⟨fun h => hp.necessary he G (fun F hf => batch_poly_of_size (h F hf).poly),
    fun hs _ hf => hp.near he hs hf hg⟩

theorem InBand.size_iff (hg : NearFewRows G) :
    (∀ F : Tables, (∀ᶠ n in atTop, P n (F n) (G n)) →
      PolynomiallyBounded (fun n => size (F n))) ↔ SparseScale T e :=
  ⟨fun h => hp.necessary he G (fun F hf => batch_poly_of_size (h F hf)),
    fun hs _ hf => (hp.near he hs hf hg).poly⟩

theorem InBand.price_iff (hg : NearFewRows G) :
    (∀ F : Tables, (∀ᶠ n in atTop, P n (F n) (G n)) →
      PolynomiallyBounded (fun n => batchSize (F n))) ↔ SparseScale T e :=
  ⟨hp.necessary he G,fun hs _ hf => batch_poly_of_size (hp.near he hs hf hg).poly⟩

theorem InBand.all_signed_iff :
    (∀ F G : Tables, (∀ᶠ n in atTop, P n (F n) (G n)) → Patch SignedReadout F G) ↔
      SparseScale T e :=
  ⟨fun h => (hp.signed_iff he FewRows.empty).mp fun F => h F _,
    fun hs _ _ => hp.patch he hs⟩

theorem InBand.all_patch_iff :
    (∀ F G : Tables, (∀ᶠ n in atTop, P n (F n) (G n)) → Patch Readout F G) ↔
      SparseScale T e :=
  ⟨fun h => (hp.patch_iff he FewRows.empty).mp fun F => h F _,
    fun hs _ _ hf => (hp.patch he hs hf).unsigned⟩

omit hp in
theorem sparseScale_iff : SparseScale T e ↔ ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ᶠ n in atTop, 0 < T n ∧ e n * 2^n ≤ (T n:ℝ) * p n := by
  unfold SparseScale
  constructor
  · intro hs
    refine ⟨fun n => 4 * (radius n (T n) (e n) + 1),by fun_prop,?_⟩
    obtain ⟨p,hp⟩ := hs
    filter_upwards [hp,power_domination p] with n hn he'
    have ht : 0 < T n := by
      by_contra! h
      have hh := hn.trans_lt he'
      simp [radius,Nat.eq_zero_of_le_zero h] at hh
    refine ⟨ht,?_⟩
    push_cast
    exact (radius_upper ht).trans (by apply le_of_eq; ring)
  rintro ⟨p,hp,hh⟩
  apply hp.mono
  filter_upwards [hh,he] with n hn hε
  have ht := hn.1
  have hu : (radius n (T n) (e n):ℝ) ≤ p n := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < T n by positivity)
    apply le_trans _ ((radius_lower (k := T n) hε.1).trans hn.2)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact_mod_cast hu

end Noise

end QGCT.Masking
