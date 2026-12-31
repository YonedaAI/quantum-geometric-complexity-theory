module

public import QGCT.Masking.QuerySparseThreshold

/-!
# Combining measurements with different precision scales

Positive comparison can be restricted to arbitrary widths by filling
all other widths with equal pairs. For the converse a single class of
perturbations supports the intersection of any two tests.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Joint

open Magnitude (Tests Signed Enough Preserves)
open Mixed (Schedule Band pair)

variable {M N T : Tests} {U V : ℕ → Set ℕ} {A : ℕ → ℕ → Set ℕ}
    {j d n c : ℕ} {a b : ℝ}

def Transfers (U : ℕ → Set ℕ) (M : Tests) :=
  ∀ K, Scale K → ∀ f g : Tables,
    (∀ᶠ n in atTop, f n = g n ∨ 2*K n ∈ U n ∧ M n (f n) (g n)) → Noise.Comparable f g

def Tolerates (U : ℕ → Set ℕ) (M : Tests) :=
  ∃ a : ℝ, 1 < a ∧ ∃ D : ℕ → ℕ, PolynomiallyBounded D ∧
    ∀ᶠ n in atTop, ∀ f g, Signed (U n) f g → Band f g (D n) (a^n) → M n f g

structure Criterion (U : ℕ → Set ℕ) (M : Tests) : Prop where
  upper : Transfers U M
  lower : Tolerates U M

def union (U V : ℕ → Set ℕ) : ℕ → Set ℕ := fun n => U n ∪ V n

theorem Transfers.combine (h : Transfers U M) (k : Transfers V N)
    (ht : ∀ n f g, T n f g → M n f g ∧ N n f g) :
    Transfers (union U V) T := by
  intro K hK f g he
  let w : Tables := fun n => if 2*K n ∈ U n then g n else f n
  have hw : Noise.Comparable f w := by
    apply h K hK
    filter_upwards [he] with n hn
    unfold w
    split_ifs with hU
    · exact hn.imp_right fun hh => ⟨hU,(ht _ _ _ hh.2).1⟩
    exact Or.inl rfl
  have hv : Noise.Comparable w g := by
    apply k K hK
    filter_upwards [he] with n hn
    unfold w
    split_ifs with hU
    · exact Or.inl rfl
    exact hn.imp_right fun hh => ⟨Or.resolve_left hh.1 hU,(ht _ _ _ hh.2).2⟩
  exact ⟨hw.1.trans hv.1,hw.2.trans hv.2⟩

theorem Transfers.mono (h : Transfers V M) (hu : ∀ n, U n ⊆ V n) : Transfers U M :=
  fun K hK f g he => h K hK f g (he.mono fun n hn =>
    hn.imp_right fun hh => ⟨hu n hh.1,hh.2⟩)

def limited (A : ℕ → ℕ → Set ℕ) (j : ℕ) (n : ℕ) :=
  {d | ∃ c, 0 < c ∧ c ≤ j ∧ d ∈ A c n}

theorem Transfers.finite (h : ∀ c, 0 < c → c ≤ j → Transfers (A c) M) :
    Transfers (limited A j) M := by
  induction j with
  | zero =>
    intro K hK f g he
    have hx : ∀ᶠ n in atTop, f n = g n := by
      filter_upwards [he] with n hn
      exact hn.resolve_right fun hh => by obtain ⟨c,hc,hl,_⟩ := hh.1;omega
    have hh (R : Magnitude.Resource) :
        PolynomiallyBounded (fun n => R (f n)) ↔ PolynomiallyBounded (fun n => R (g n)) :=
      ⟨fun hp => hp.mono (hx.mono fun n hn => by dsimp only; rw [hn]),
        fun hp => hp.mono (hx.mono fun n hn => by dsimp only; rw [hn])⟩
    exact ⟨hh _,hh _⟩
  | succ j ih =>
    have hu := ih (fun c hp hl => h c hp (Nat.le_succ_of_le hl))
    apply (hu.combine (T := M) (h (j+1) (by omega) le_rfl) (fun _ _ _ hh => ⟨hh,hh⟩)).mono
    rintro n d ⟨c,hc,hl,he⟩
    rcases Nat.eq_or_lt_of_le hl with rfl|hm
    · exact Or.inr he
    exact Or.inl ⟨c,hc,by omega,he⟩

theorem band_mono {f g : BooleanFunction n} (h : Band f g d a) (hj : j ≤ d) (ha : a ≤ b) :
    Band f g j b := by
  intro k hk xs
  have hh := mul_le_mul_of_nonneg_right ha (Oscillation.scale_pos n 1).le
  exact (h k (hk.trans hj) xs).imp_right fun he =>
    ⟨he.1.trans ha,he.2.1.trans hh,he.2.2.trans hh⟩

theorem Tolerates.combine (h : Tolerates U M) (k : Tolerates V N) :
    Tolerates (union U V) (pair M N) := by
  obtain ⟨a,ha,D,hD,hu⟩ := h
  obtain ⟨b,hb,E,hE,hv⟩ := k
  refine ⟨min a b,lt_min ha hb,fun n => D n + E n,by fun_prop,?_⟩
  filter_upwards [hu,hv] with n hn hm
  intro f g hs hh
  have hp := zero_le_one.trans (lt_min ha hb).le
  exact ⟨hn f g (fun d hd => hs d (.inl hd)) (band_mono hh (Nat.le_add_right ..)
    (pow_le_pow_left₀ hp (min_le_left _ _) _)),
    hm f g (fun d hd => hs d (.inr hd)) (band_mono hh (Nat.le_add_left ..)
    (pow_le_pow_left₀ hp (min_le_right _ _) _))⟩

theorem Criterion.combine (h : Criterion U M) (k : Criterion V N) :
    Criterion (union U V) (pair M N) :=
  ⟨h.upper.combine k.upper (fun _ _ _ hh => hh),h.lower.combine k.lower⟩

end Coherent.Joint

end QGCT.Masking
