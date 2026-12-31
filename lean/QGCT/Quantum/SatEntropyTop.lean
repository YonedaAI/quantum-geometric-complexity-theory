module

public import QGCT.Quantum.SatEntropyDecoder

/-!
# Sharp entropy rate for antichains of satisfiable unit-clause inputs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function
open Cslib Cslib.Circuits.Boolean Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open QGCT.Quantum.SatRoute QGCT.Quantum.SatRobust
open scoped Classical

namespace QGCT.Quantum.SatEntropy

variable {d L M n : ℕ} {F : CNF ℕ} {δ β : ℝ}

lemma positive_suffix (hm : 190 ≤ M) :
    ∃ x : BitString M, Valid x ∧ Prefix.sat.language.slice M x = true := by
  obtain ⟨a,m,he⟩ := available hm
  subst M
  refine ⟨(encCNF (padding a m)).get,⟨_,List.ofFn_get _,?_⟩,?_⟩
  · intro c hc
    simp only [padding,List.mem_append,List.mem_replicate] at hc
    rcases hc with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
  rw [exact_sat (List.ofFn_get _)]
  refine ⟨fun _ => true,?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  simp only [padding,List.mem_append,List.mem_replicate] at hc
  rcases hc with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp

/-- A matching unconditional leading exponent. The first unit
contains the entire label and the short suffix uses only positive
units. This antichain does not rely on a circuit lower bound. -/
theorem antichain (hL : 512 ≤ L) :
    ∃ e : BitString ((L-233)/8) ↪ BitString L,
      (∀ u, Valid (e u) ∧ Prefix.sat.language.slice L (e u) = true) ∧
      ∀ u v, SatRobust.support (e u) ⊆ SatRobust.support (e v) → u = v := by
  let d := (L-233)/8
  let M := L - SatRobust.width d
  have he : L = SatRobust.width d + M := by unfold M SatRobust.width d;omega
  have hm : M < SatRobust.width d := by unfold M SatRobust.width d;omega
  have hp : 190 ≤ M := by unfold M SatRobust.width d;omega
  obtain ⟨x,hx,hs⟩ := positive_suffix hp
  have hh (u : BitString d) : ∃ y : BitString L, Block u y ∧
      Prefix.sat.language.slice L y = true := by
    obtain ⟨e,p,hp⟩ := restrictions u he hm
    exact ⟨_,(hp x hx).1,(hp x hx).2.trans hs⟩
  choose e hh' using hh
  have hi : Injective e := by
    intro u v huv
    exact (hh' u).1.disjoint (huv.symm ▸ (hh' v).1)
  refine ⟨⟨e,hi⟩,fun u => ⟨(hh' u).1.valid,(hh' u).2⟩,fun u v => ?_⟩
  exact (hh' u).1.incomparable (hh' v).1 he hm

def yes (L : ℕ) : Finset (BitString L) := univ.filter fun x =>
  Valid x ∧ Prefix.sat.language.slice L x = true

def yesCount (L : ℕ) := ((yes L).image keys).card

theorem yes_le (L : ℕ) : yesCount L ≤ count L := card_le_card (image_mono _ (subset_univ _))

def Independent (U : Finset (BitString L)) :=
  ∀ x ∈ U, ∀ y ∈ U, SatRobust.support x ⊆ SatRobust.support y → x = y

/-- Maximum number of satisfiable canonical unit CNFs of length L
with pairwise incomparable variable sets. -/
def maximum (L : ℕ) := ((yes L).powerset.filter Independent).sup Finset.card

theorem maximum_le (L : ℕ) : maximum L ≤ yesCount L := by
  refine Finset.sup_le fun U hU => ?_
  obtain ⟨hs,hi⟩ := mem_filter.mp hU
  have hj : Set.InjOn (@keys L) ↑U := by
    intro x hx y hy he
    apply hi _ hx _ hy
    rw [support_eq,support_eq,he]
  rw [← card_image_of_injOn hj]
  exact card_le_card (image_mono _ (mem_powerset.mp hs))

lemma certified {U : Finset (BitString L)} (hu : U ⊆ yes L) (hi : Independent U) :
    U.card ≤ maximum L :=
  le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hu,hi⟩)

theorem maximum_lower (hL : 512 ≤ L) : 2^((L-233)/8) ≤ maximum L := by
  obtain ⟨e,he,hi⟩ := antichain hL
  have hh : (univ.image e).card = 2^((L-233)/8) := by
    rw [card_image_of_injective _ e.injective]
    simp [BitString]
  rw [← hh]
  refine certified ?_ ?_
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,he u⟩
  intro x hx y hy hs
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  exact congrArg e (hi u v hs)

/-- The common exponential rate, independent of any hardness hypothesis. -/
theorem rate (f : ℕ → ℕ) (hl : ∀ L, maximum L ≤ f L) (hu : ∀ L, f L ≤ count L) :
    Tendsto (fun L : ℕ => Real.logb 2 (f L) / L) atTop (nhds (1/8)) := by
  have hp (L : ℕ) (hL : 512 ≤ L) : (2:ℝ)^((L-233)/8) ≤ f L := by
    exact_mod_cast (maximum_lower hL).trans (hl L)
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => ?_⟩
  · have ht : Tendsto (fun L : ℕ => (1/8-r)*L) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 512,ht.eventually (eventually_gt_atTop 30)] with L hL hi
    have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) (hp L hL)
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at he
    have hx : (L:ℝ) ≤ 8*((L-233)/8:ℕ) + 240 := by
      exact_mod_cast (by omega : L ≤ 8*((L-233)/8) + 240)
    exact (lt_div_iff₀ (by exact_mod_cast (by omega : 0 < L) : (0:ℝ) < L)).mpr
      (by linarith only [hi,hx,he])
  filter_upwards [eventually_ge_atTop 512,count_upper hr] with L hL hi
  have hv : 0 < (f L:ℝ) := lt_of_lt_of_le (by positivity) (hp L hL)
  have hh := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) hv
    (show (f L:ℝ) < 2^⌊r*L⌋₊ by exact_mod_cast (hu L).trans_lt hi)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hh
  have hr' : 0 < r := by linarith
  exact (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < L) : (0:ℝ) < L)).mpr
    (hh.trans_le (Nat.floor_le (by positivity)))

theorem maximum_rate :
    Tendsto (fun L : ℕ => Real.logb 2 (maximum L) / L) atTop (nhds (1/8)) :=
  rate _ (fun _ => le_rfl) (fun L => (maximum_le L).trans (yes_le L))

theorem count_rate :
    Tendsto (fun L : ℕ => Real.logb 2 (count L) / L) atTop (nhds (1/8)) :=
  rate _ (fun L => (maximum_le L).trans (yes_le L)) (fun _ => le_rfl)

end QGCT.Quantum.SatEntropy
