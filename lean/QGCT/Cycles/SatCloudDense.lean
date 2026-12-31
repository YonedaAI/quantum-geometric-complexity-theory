module

public import QGCT.Cycles.SatCloudConcentration

/-!
# An almost half-length threshold at every large length

Even a separate algebraic certificate for each positive word must have
order near half of the raw length if the classical bit supports a
polynomial-query relay. Below this order there are 2^(t-1) disjoint
positive verifier rows in a single color also seen on negative words.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


open Filter

variable {b t : ℕ} {A : Type*} [Ring A]

def Supported (A : Type*) [Ring A] (n k : ℕ) (f : Word → Bool) :=
  ∀ x : Word, x.length = n → x ∈ sat.language → Support A k f x

theorem Low.supported {φ : Bool → A} (hφ : Function.Injective φ)
    (h : Low n k (φ ∘ f)) : Supported A n k f := by
  intro x hx _
  subst n
  refine ⟨_,h.sub (Low.constant _ _ (φ (!f x))),sub_ne_zero.mpr ?_,fun y _ hy => ?_⟩
  · exact fun he => (Bool.not_eq_self (f x)).mp (hφ he).symm
  by_contra he
  apply hy
  exact sub_eq_zero.mpr (congrArg φ (Bool.eq_not_of_ne he))

theorem Adaptive.supported [Nontrivial A] (h : Adaptive A n f k) :
    Supported A n k f := Low.supported (embed_injective _) h.low

theorem Supported.packed (h : Supported A (span b t p q) k f)
    (hb : 1 ≤ b) (ht : t ≤ 2^b) (hk : k < t*(4*b+9)) :
    Nonempty (Cloud f (span b t p q) (2^(t-1))) := by
  cases t with
  | zero => simp at hk
  | succ t =>
    refine (separated_packed hb ht).mono_cloud (fun u => ?_)
    obtain ⟨F,hF⟩ := packed_isolated (p := p) (q := q) u ht hk
    have hd := (h _ (packed_length u ht) (packed_yes u hb)).dark hF
    rwa [packed_length _ ht] at hd

def slots (n : ℕ) := (n-190)/(8*n.size+19)
def directions (n : ℕ) := slots n * (4*n.size+9)

theorem budget (n : ℕ) : slots n * (8*n.size+19) ≤ n-190 := Nat.div_mul_le_self ..

theorem slots_le (n : ℕ) : slots n ≤ 2^n.size := by
  have h : slots n ≤ n := (Nat.div_le_self ..).trans (Nat.sub_le n 190)
  exact h.trans (Nat.size_le.mp le_rfl).le

theorem slots_ge (hn : 380 ≤ n) : size n ≤ slots n := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 8*n.size+19)).mpr
  have h : size n * (2*(8*n.size+19)) ≤ n :=
    (Nat.mul_le_mul_left _ (show 2*(8*n.size+19) ≤ factor n by unfold factor;omega)).trans
      (Nat.div_mul_le_self ..)
  rw [mul_left_comm] at h
  omega

theorem packing (hn : 190 ≤ n) : ∃ p q, span n.size (slots n) p q = n := by
  have h := budget n
  obtain ⟨p,q,he⟩ := fill (a := n - slots n*(8*n.size+19)) (by omega)
  exact ⟨p,q,by unfold span;omega⟩

theorem size_pos (hn : 190 ≤ n) : 1 ≤ n.size :=
  Nat.lt_size.mpr (by simpa using (show 1 ≤ n by omega))

theorem Supported.cloud (h : Supported A n k f) (hn : 190 ≤ n) (hk : k < directions n) :
    Nonempty (Cloud f n (2^(slots n-1))) := by
  obtain ⟨p,q,he⟩ := packing hn
  have hs : Supported A (span n.size (slots n) p q) k f := he.symm ▸ h
  have hc := hs.packed (size_pos hn) (slots_le n) hk
  rwa [he] at hc

theorem Low.cloud {φ : Bool → A} (hφ : Function.Injective φ)
    (h : Low n k (φ ∘ f)) (hn : 190 ≤ n) (hk : k < directions n) :
    Nonempty (Cloud f n (2^(slots n-1))) :=
  (Low.supported hφ h).cloud hn hk

theorem Adaptive.cloud [Nontrivial A] (h : Adaptive A n f k)
    (hn : 190 ≤ n) (hk : k < directions n) :
    Nonempty (Cloud f n (2^(slots n-1))) := h.supported.cloud hn hk

theorem slots_eventually (a d : ℕ) :
    ∀ᶠ n : ℕ in atTop, 190 ≤ n ∧ a*(n+1)^d < 2^(slots n-1) := by
  filter_upwards [adequate a d,eventually_ge_atTop 380] with n hs hn
  have ht := slots_ge hn
  exact ⟨by omega,(raw_power ..).trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem assisted_support (A : Type*) [Ring A] (ha : Assisted f d) :
    ∀ᶠ n : ℕ in atTop, ∀ k, Supported A n k f → directions n ≤ k := by
  filter_upwards [slots_eventually 36 (d*2)] with n hn
  intro k hk
  by_contra! h
  obtain ⟨C⟩ := hk.cloud hn.1 h
  exact hn.2.not_ge (C.bound ha)


theorem directions_gap (n : ℕ) :
    2*directions n + slots n ≤ n ∧ n < 2*directions n + slots n + 8*n.size + 209 := by
  have ht : slots n * (8*n.size+19) = 2*directions n + slots n := by
    unfold directions
    ring
  have h := budget n
  have he : n-190 < (slots n + 1)*(8*n.size+19) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 8*n.size+19)).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul] at he
  omega

theorem half_eventually (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, a*n ≤ (2*a+1)*directions n := by
  filter_upwards [adequate (217*a) 0,eventually_ge_atTop (2^a),
    eventually_ge_atTop 380] with n hs hn hn'
  have ha := Nat.lt_size.mpr hn
  have ht := slots_ge hn'
  have hp := size_pos (by omega : 190 ≤ n)
  have hm : a * (8*n.size+209) ≤ slots n * n.size := by
    calc
      _ ≤ a * (217*n.size) := Nat.mul_le_mul_left _ (by omega)
      _ = (217*a)*n.size := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hu : a * slots n ≤ slots n * n.size := by
    rw [mul_comm a]
    exact Nat.mul_le_mul_left _ ha.le
  have hg := Nat.mul_le_mul_left a (directions_gap n).2.le
  unfold directions at hg ⊢
  nlinarith

theorem half_necessary (A : Type*) [Ring A] (ha : Assisted f d) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k, Supported A n k f → a*n ≤ (2*a+1)*k := by
  filter_upwards [half_eventually a,assisted_support A ha] with n hn hs
  exact fun k hk => hn.trans (Nat.mul_le_mul_left _ (hs k hk))

theorem half_clouds (a : ℕ)
    (h : ∃ᶠ n : ℕ in atTop, ∃ k, Supported A n k f ∧ (2*a+1)*k < a*n)
    (c d N : ℕ) :
    ∃ n ≥ N, ∃ r > c*(n+1)^d, Nonempty (Cloud f n r) := by
  obtain ⟨n,⟨k,hk,hk'⟩,hn,hl,hm,hr⟩ := (h.and_eventually ((eventually_ge_atTop N).and
    ((half_eventually a).and (slots_eventually c d)))).exists
  exact ⟨n,hn,_,hr,hk.cloud hm
    (Nat.lt_of_mul_lt_mul_left (hk'.trans_le hl))⟩

end CloudGeometry

end QGCT.Cycles
