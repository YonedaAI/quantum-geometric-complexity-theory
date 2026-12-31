module

public import QGCT.Masking.NoiseLocal

/-!
# A sharp precision criterion for local translation updates

The reference may have exponentially many distinct translates.
It suffices to maintain polynomially many probes with local updates,
polynomial cost and polynomially many failures per check. For a
single even tensor the updates must also commute with output flip.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter

namespace Noise

variable {F G : Tables} {T D : ℕ → ℕ} {e : ℕ → ℝ} {signed : Bool}
  {P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop}

def Machines (signed : Bool) (D : ℕ → ℕ) (G : Tables) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in atTop,
    ∃ s ≤ p n, ∃ C : Machine n s, C.Local (D n) ∧ (signed → C.Equivariant) ∧
      C.Cheap (p n) ∧ ∀ i j, C.faults (G n) i j ≤ p n

theorem Machines.poly (h : Machines signed D F) : PolynomiallyBounded (fun n => size (F n)) := by
  obtain ⟨p,hp,hh⟩ := h
  have hb : PolynomiallyBounded (fun n => n +
      (p n + n * (p n * (p n+4)) + n * (p n * p n) * (2*n+2) + 5)) := by fun_prop
  apply hb.mono
  filter_upwards [hh] with n hn
  obtain ⟨s,hs,C,_,_,hc,hg⟩ := hn
  have ht := C.mistakes_le hg
  apply (C.cost (F n) hc).trans
  have hm : C.mistakes (F n) univ ≤ n * (p n * p n) := ht.trans (by gcongr)
  gcongr

theorem Machines.transfer (hg : Machines signed D G) {r : ℕ → ℕ} (hr : PolynomiallyBounded r)
    (h : ∀ᶠ n in atTop, ∀ s (C : Machine n s), C.Local (D n) → (signed → C.Equivariant) →
      ∀ i j, C.faults (F n) i j ≤ C.faults (G n) i j + r n) :
    Machines signed D F := by
  obtain ⟨p,hp,hh⟩ := hg
  refine ⟨fun n => p n + r n,by fun_prop,?_⟩
  filter_upwards [hh,h] with n hn ht
  obtain ⟨s,hs,C,hl,he,hc,hg⟩ := hn
  exact ⟨s,hs.trans (Nat.le_add_right _ _),C,hl,he,
    fun i j => (hc i j).trans (Nat.le_add_right _ _),
    fun i j => (ht s C hl he i j).trans (Nat.add_le_add_right (hg i j) _)⟩

theorem Machines.tv (hg : Machines signed D G) {r : ℕ → ℕ} (hr : PolynomiallyBounded r)
    (he : ∀ᶠ n in atTop, 2 * e n * 2^n ≤ (r n:ℝ))
    (h : ∀ᶠ n in atTop, TVClose (F n) (G n) (D n) (e n)) :
    Machines signed D F := by
  apply hg.transfer hr
  filter_upwards [h,he] with n hn hε
  exact fun _ C hl _ => C.tv_faults hl hn hε

theorem Machines.even (hg : Machines true (fun n => 2*T n) G)
    {r : ℕ → ℕ} (hr : PolynomiallyBounded r)
    (he : ∀ᶠ n in atTop, (e n * 2^n)^2 ≤ (r n:ℝ))
    (h : ∀ᶠ n in atTop, EvenClose (F n) (G n) (T n) (e n)) :
    Machines true (fun n => 2*T n) F := by
  apply hg.transfer hr
  filter_upwards [h,he] with n hn hε
  exact fun _ C hl hu => C.even_faults hl (hu rfl) hn hε

theorem SparseScale.raw (hs : SparseScale T e) (ht : PolynomiallyBounded T) (he : Admissible e) :
    ∃ r : ℕ → ℕ, PolynomiallyBounded r ∧ ∀ᶠ n in atTop, 2 * e n * 2^n ≤ (r n:ℝ) := by
  obtain ⟨p,hp,hh⟩ := (sparseScale_iff he).mp hs
  refine ⟨fun n => 2 * (T n * p n),by fun_prop,?_⟩
  filter_upwards [hh] with n hn
  push_cast
  linarith [hn.2]

theorem InBand.machine (hp : InBand P T e) (he : Admissible e) (ht : PolynomiallyBounded T)
    (hs : SparseScale T e) (h : ∀ᶠ n in atTop, P n (F n) (G n))
    (hg : Machines true (fun n => 2*T n) G) :
    Machines true (fun n => 2*T n) F := by
  obtain ⟨r,hr,hh⟩ := hs.raw ht he
  apply hg.even (e := fun n => 2 * e n)
    (show PolynomiallyBounded (fun n => (r n)^2) by fun_prop)
  · filter_upwards [hh,he] with n hn hε
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by have := hε.1; positivity) hn _
  filter_upwards [hp,h,he] with n hn hfg hε
  rcases (hn _ _).2 hfg with htv|hev
  · exact htv.entries _ le_rfl
  exact fun xs => (hev xs).trans (by linarith [hε.1])

theorem tv_machines_iff (he : Admissible e) (ht : PolynomiallyBounded T)
    (hg : Machines signed (fun n => 2*T n) G) :
    (∀ F : Tables, (∀ᶠ n in atTop, TVClose (F n) (G n) (2*T n) (e n)) →
      Machines signed (fun n => 2*T n) F) ↔ SparseScale T e := by
  constructor
  · intro h
    exact (InBand.tv T e).necessary he G (fun F hf => batch_poly_of_size (h F hf).poly)
  intro hs _ hf
  obtain ⟨r,hr,hh⟩ := hs.raw ht he
  exact hg.tv hr hh hf

variable (hp : InBand P T e) (he : Admissible e) (ht : PolynomiallyBounded T)
    (hg : Machines true (fun n => 2*T n) G)
include hp he ht hg

theorem InBand.machine_iff :
    (∀ F : Tables, (∀ᶠ n in atTop, P n (F n) (G n)) →
      Machines true (fun n => 2*T n) F) ↔ SparseScale T e :=
  ⟨fun h => hp.necessary he G (fun F hf => batch_poly_of_size (h F hf).poly),
    fun hs _ h => hp.machine he ht hs h hg⟩

theorem InBand.machine_size_iff :
    (∀ F : Tables, (∀ᶠ n in atTop, P n (F n) (G n)) →
      PolynomiallyBounded (fun n => size (F n))) ↔ SparseScale T e :=
  ⟨fun h => hp.necessary he G (fun F hf => batch_poly_of_size (h F hf)),
    fun hs _ h => (hp.machine he ht hs h hg).poly⟩

theorem InBand.machine_price_iff :
    (∀ F : Tables, (∀ᶠ n in atTop, P n (F n) (G n)) →
      PolynomiallyBounded (fun n => batchSize (F n))) ↔ SparseScale T e :=
  ⟨hp.necessary he G,fun hs _ h => batch_poly_of_size (hp.machine he ht hs h hg).poly⟩

end Noise

end QGCT.Masking
