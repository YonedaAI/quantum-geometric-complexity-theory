module

public import QGCT.Cycles.SatCloudHalf

/-!
# Exact reflection threshold and maximal cloud rate

Below floor(n/2) every color on the entire raw slice is represented by
a negative word of the same length. Every separated family can then
supply its larger color class, independently of its construction.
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

variable {m : ℕ}

section Additive

variable {A : Type*} [AddCommGroup A]

theorem Low.extend {g : Word → A} (h : Low n k g) (hk : k < n/2) (c : A)
    (hd : ∀ x : Word, x.length = n → x ∉ sat.language → g x = c) :
    ∀ x : Word, x.length = n → g x = c := by
  have hv := sat_vanish A n (h.sub (Low.constant n k c)) hk (fun x hx he =>
    Classical.byContradiction fun hn => he (sub_eq_zero.mpr (hd x hx hn)))
  exact fun x hx => sub_eq_zero.mp (hv x hx)

theorem Low.reflects {φ : Bool → A} (hφ : Function.Injective φ)
    (h : Low n k (φ ∘ f)) (hk : k < n/2) : Reflects f n := by
  intro x hx
  by_contra hn
  have ho := h.extend hk (φ (!f x)) (fun y hy hd =>
    congrArg φ (Bool.eq_not_of_ne fun he => hn ⟨y,hy,hd,he⟩))
  exact (Bool.not_eq_self (f x)).mp (hφ (ho x hx)).symm

theorem reflection_iff (hn : 2 ≤ n) {φ : Bool → A} (hφ : Function.Injective φ) :
    (∀ f : Word → Bool, Low n k (φ ∘ f) → Reflects f n) ↔ k < n/2 := by
  refine ⟨fun h => ?_,fun hk _ hf => Low.reflects hφ hf hk⟩
  by_contra! hk
  let g := fullSignal true
  have hl : Local n (n/2) (φ ∘ g) := by
    obtain ⟨S,hs,he⟩ := full_local n true
    exact ⟨S,hs,fun x y hx hy ha => congrArg φ (he _ _ hx hy ha)⟩
  obtain ⟨y,hy,hd,he⟩ := h g ((Low.local_term hl).mono hk) _ (List.length_replicate
    (a := true) (n := n))
  apply hd
  apply full_positive y (by omega)
  by_contra hh
  have hnz := full_nonzero n (c := true) (by decide)
  exact hnz (he.symm.trans (ite_eq_right hh))

theorem Low.all_tags {φ : Bool → A} (hφ : Function.Injective φ)
    (h : Low (QGCT.Relay.width m) k (φ ∘ f)) (hm : 2 ≤ m)
    (hk : k < QGCT.Relay.width m / 2) (q : ℕ) : Mixed f m q :=
  (Low.reflects hφ h hk).mixed hm q

end Additive

theorem Reflects.packed (h : Reflects f n) (hn : 380 ≤ n) (ht : 1 ≤ slots n) :
    Nonempty (Cloud f n (2^(slots n-1))) := by
  obtain ⟨p,q,he⟩ := packing (by omega : 190 ≤ n)
  let t := slots n - 1
  have ht' : t+1 = slots n := by omega
  have hy : Separated (fun u : BitString (t+1) => CloudGeometry.packed n.size p q u) n := by
    have hs := separated_packed (size_pos (by omega : 190 ≤ n))
      (p := p) (q := q) (t := t+1) (by rw [ht'];exact slots_le n)
    rwa [show span n.size (t+1) p q = n by rwa [ht']] at hs
  exact hy.mono_cloud (fun u => h _ (hy.lengths u))

theorem reflection_rate (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Word → Bool, Reflects f n →
      Nonempty (Cloud f n (2^(slots n-1))) ∧
        ∀ (g : Word → Bool) (r : ℕ), Cloud g n r → r^c ≤ (2^(slots n-1))^(c+1) := by
  filter_upwards [optimal_power c,adequate 0 0,eventually_ge_atTop 380] with n hh hs hn
  have ht := slots_ge hn
  intro f hf
  refine ⟨hf.packed hn (by omega),fun g r C => ?_⟩
  simpa only [Fintype.card_fin] using
    hh (Fin r) C.sample ⟨C.sample_length,C.light,C.orthogonal⟩

section Algebraic
variable {A : Type*} [Ring A]

theorem Support.reflect {x : Word} (h : Support A k f x) (hk : k < x.length/2) :
    NegativeColor f x.length (f x) := by
  obtain ⟨g,hg,hx,hs⟩ := h
  by_contra hn
  exact hx (sat_vanish A x.length hg hk (fun y hy he =>
    Classical.byContradiction (fun hd => hn ⟨y,hy,hd,hs _ hy he⟩)) _ rfl)

theorem Supported.reflects (h : Supported A n k f) (hk : k < n/2) :
    Reflects f n := by
  intro x hx
  by_cases hp : x ∈ sat.language
  · subst n
    exact (h _ rfl hp).reflect hk
  exact ⟨x,hx,hp,rfl⟩

theorem support_rate (A : Type*) [Ring A] (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (f : Word → Bool) (k : ℕ), Supported A n k f →
      k < n/2 →
      Nonempty (Cloud f n (2^(slots n-1))) ∧
        ∀ (g : Word → Bool) (r : ℕ), Cloud g n r → r^c ≤ (2^(slots n-1))^(c+1) := by
  filter_upwards [reflection_rate c] with n hh
  exact fun f k hs hk => hh f (hs.reflects hk)

theorem necessary_order (A : Type*) [Ring A] (ha : Assisted f d) :
    ∀ᶠ n : ℕ in atTop, ∀ k, Supported A n k f → n/2 ≤ k := by
  filter_upwards [support_rate A 1,slots_eventually 36 (d*2)] with n hh hn
  intro k hs
  by_contra! hk
  obtain ⟨C⟩ := (hh f k hs hk).1
  exact hn.2.not_ge (C.bound ha)

end Algebraic


end CloudGeometry

end QGCT.Cycles
