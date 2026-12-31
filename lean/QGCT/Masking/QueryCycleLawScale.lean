module

public import QGCT.Masking.QueryCycleLawGap

/-!
# Sufficiency from individual even parity observations

Selecting one adequate even length at each width is enough, even
when the corresponding power varies. This proves transfer already
for fixed samples and allows arbitrary adaptive tests in addition.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Mixed

variable {U : Schedule} {j : ℕ} {b : ℝ} {r : ℕ → ℕ} {f g : Tables}
  {R : Magnitude.Resource} {T : Magnitude.Tests}

def evenTest (c : ℕ) (b : ℝ) (r : ℕ → ℕ) : Magnitude.Tests := fun n x y =>
  Cycles.Close x y c (2*r n) (2*(2^c/b)^n)

def Sees (U : Schedule) (b : ℝ) (T : Magnitude.Tests) :=
  ∀ᶠ n in atTop, ∀ f g, T n f g → ∀ d, ∀ c ∈ U n d,
    Cycles.Close f g c d (2*(2^c/b)^n)

theorem even_join (hb : 0 < b)
    (hu : ∀ᶠ n in atTop, 2*r n ∈ Uses U j n)
    (hc : ∀ c, 0 < c → c ≤ j → Magnitude.Preserves (evenTest c b r) R)
    (h : ∀ᶠ n in atTop, ∀ d, ∀ c ∈ U n d, Cycles.Close (f n) (g n) c d (2*(2^c/b)^n))
    (hf : PolynomiallyBounded (fun n => R (f n))) :
    PolynomiallyBounded (fun n => R (g n)) := by
  let y (c : ℕ) : Tables := fun n => if c ∈ U n (2*r n) then g n else f n
  apply finite_cover (j := j) (p := fun c n => R (y c n))
  · intro c hp hl
    apply (hc c hp hl f (y c) ?_).mp hf
    filter_upwards [h] with n hn
    unfold evenTest y
    split_ifs with he
    · exact hn _ _ he
    intro xs
    rw [sub_self,abs_zero]
    positivity
  filter_upwards [hu] with n hn
  obtain ⟨c,he,hp,hl⟩ := hn
  exact ⟨c,hp,hl,by simp [y,he]⟩

theorem Sees.combine (ht : Sees U b T) (hb : 0 < b)
    (hu : ∀ᶠ n in atTop, 2*r n ∈ Uses U j n)
    (hc : ∀ c, 0 < c → c ≤ j → Cycles.Both (evenTest c b r)) :
    Cycles.Both T := by
  have hh (R : Magnitude.Resource)
      (hp : ∀ c, 0 < c → c ≤ j → Magnitude.Preserves (evenTest c b r) R) :
      Magnitude.Preserves T R := by
    intro f g h
    have he := (h.and ht).mono fun n hn => hn.2 _ _ hn.1
    exact ⟨even_join hb hu hp he,even_join hb hu hp
      (he.mono fun _ hn d c hc => (hn d c hc).symm)⟩
  exact ⟨hh _ (fun c hp hl => (hc c hp hl).1),hh _ (fun c hp hl => (hc c hp hl).2)⟩

theorem Sees.sufficient (ht : Sees U b T) (hb : 0 < b)
    (hu : Magnitude.Enough (usable U b)) : Cycles.Both T := by
  obtain ⟨j,he⟩ := good_cut b
  have hh : usable U b = Uses U j := by
    ext n d
    exact exists_congr fun c => and_congr_right fun _ => and_congr_right fun h => (he c h).symm
  rw [hh] at hu
  obtain ⟨r,hr,hm⟩ := Magnitude.enough_iff.mp hu
  apply ht.combine hb hm
  intro c hp hl
  rw [Cycles.both_iff]
  intro f g h
  rcases (he c hp).mp hl with hh|⟨ho,hh⟩
  · exact Cycles.strict_twice hp ((Cycles.lt_iff hp hb).mpr hh) hr h
  exact Cycles.odd_twice ho ((Cycles.le_iff hp hb).mpr hh) hr h

theorem Sees.square (ht : Sees U b T) (hb : 0 < b)
    (hu : Cycles.Square (admitted U b)) : Cycles.Both T := by
  obtain ⟨j,_,he⟩ := cutoff b
  have hh : admitted U b = Uses U j := by
    ext n d
    exact exists_congr fun c => and_congr_right fun _ => and_congr_right fun h => (he c h).symm
  rw [hh] at hu
  obtain ⟨r,hr,hm⟩ := hu
  let R := fun n => min n (r n)
  have hR : Scale R := Magnitude.scaled hr (Eventually.of_forall fun _ => le_rfl)
  have hp : PolynomiallyBounded R :=
    (show PolynomiallyBounded (fun n : ℕ => n) by fun_prop).mono_of_le fun _ => min_le_left _ _
  let A := fun n t => r n ^ 2 ≤ t ∧ 2*t ∈ Uses U j n
  let s := fun n => if h : ∃ t, A n t then h.choose else 0
  have hs : ∀ᶠ n in atTop, A n (s n) := by
    filter_upwards [hm] with n hn
    have hp : ∃ t, A n t := hn
    rw [show s n = hp.choose by simp [s,hp]]
    exact hp.choose_spec
  apply ht.combine hb (hs.mono fun _ h => h.2)
  intro c hc hl
  rw [Cycles.both_iff]
  intro x y h
  apply Cycles.square_twice hc ((Cycles.le_iff hc hb).mpr ((he c hc).mp hl)) hR hp
  filter_upwards [hs,h] with n hn hg
  exact hg.lower ((Nat.pow_le_pow_left (min_le_right n (r n)) _).trans hn.1)

theorem Probes.sees (ht : Probes U b T) : Sees (down U) b T :=
  Eventually.of_forall fun _ _ _ h _ _ hc => fixed_close (ht.low _ _ _ h) hc

theorem Probes.sufficient (ht : Probes U b T) (hb : 0 < b)
    (hu : Magnitude.Enough (usable (down U) b)) : Cycles.Both T :=
  ht.sees.sufficient hb hu

theorem Probes.square (ht : Probes U b T) (hb : 0 < b)
    (hu : Cycles.Square (admitted (down U) b)) : Cycles.Both T :=
  ht.sees.square hb hu

end Coherent.Mixed

end QGCT.Masking
