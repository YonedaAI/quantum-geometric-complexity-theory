module

public import QGCT.Gap.PromiseSize

/-!
# Uniqueness of the minimum ordinary completion

Every positive row dominates a prescribed positive row.
Any completion different from the disjunction therefore
needs an inversion. For a ground function attaining its
binary lower bound, this is a strict extra gate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

variable {T : Tests r} {U : Tests n} {p : Program signature n k}

variable {F : Wire (r+7*m)} {α β : ℝ}
local notation "oneWire" => Cslib.Circuits.single

theorem install_le (e : Vertex ⊕ Fin r ≃ Fin n) {x : BitString n} {a : BitString r}
    (ha : a ≤ right e x) : install e (ground 7) a ≤ x := by
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl j => simp [ground]
  | inr j => rw [install_right]; exact ha j

theorem below (g : Wire r) (m : ℕ) {x : BitString (r+7*m)} (hx : Isolation.chain g m x = true) :
    ∃ y ≤ x, activity g m y = 1 := by
  induction m with
  | zero =>
    rw [chain] at hx
    exact ⟨x,le_rfl,by simp [activity,hx]⟩
  | succ m ih =>
    let e := next (r+7*m)
    rw [chain] at hx
    cases hh : Isolation.chain g m (right e x)
    · have hs : seven (left e x) = true := by
        change (seven (left e x) || Isolation.chain g m (right e x)) = true at hx
        simpa [hh] using hx
      have ha := (chain_iff _ _ _).mp hh
      exact ⟨x,le_rfl,by simp [activity,← show e = next (r+7*m) from rfl,ha,hs]⟩
    obtain ⟨y,hy,ha⟩ := ih hh
    refine ⟨_,install_le e hy,?_⟩
    rw [activity]
    change (seven (left e _)).toNat + activity g m (right e _) = 1
    rw [left_install,right_install,ha,show seven (ground 7) = false from seven_zero]
    rfl

theorem Passes.rigid (hp : Passes (expand (full g) m) F) (hm : Monotone F) :
    F = Isolation.chain g m := by
  funext x
  cases hh : Isolation.chain g m x
  · exact hp.zero x ((zero_iff g m x).mpr ((chain_iff _ _ _).mp hh))
  obtain ⟨y,hy,ha⟩ := below g m hh
  have hl := hm hy
  rw [hp.one y ((one_iff _ _ _).mpr ha)] at hl
  exact le_antisymm le_top hl

theorem static_rank (h : minimumNot f = 0) : Monotone f := by
  have hh := (Nat.clog_le_iff_le_pow (b:=2) (by decide)).mp
    (show Nat.clog 2 (decrease (oneWire f) + 1) ≤ 0 from h.le)
  have hm := (decrease_eq_zero_iff (oneWire f)).mp (by omega)
  exact fun _ _ hxy => hm hxy 0

theorem Passes.inversion (hp : Passes (expand (full g) m) F) (hne : F ≠ Isolation.chain g m) :
    1 ≤ minimumNot F := Nat.pos_of_ne_zero (fun h => hne (hp.rigid (static_rank h)))

theorem Passes.strict (hp : Passes (expand (full g) m) F) (hg : ¬ Static g)
    (hne : F ≠ Isolation.chain g m) :
    binarySize g + 11*m + 1 ≤ poolCost {F} :=
  (Nat.add_le_add (completion_binary hg hp) (hp.inversion hne)).trans (split_lower F)

theorem unique (hg : ¬ Static g) (hb : poolCost {g} = binarySize g)
    (h : ∀ x ∈ testSet g m, F x = Isolation.chain g m x) (hk : poolCost {F} ≤ poolCost {Isolation.chain g m}) :
    F = Isolation.chain g m := by
  by_contra hn
  have := (test_iff.mpr h).strict hg hn
  rw [chain_pool hg,hb] at hk
  omega

theorem sparse (hg : ¬ Static g) (hb : poolCost {g} = binarySize g) (m : ℕ) :
    ∃ S : Finset (BitString (r+7*m)),
      64^m * S.card ≤ (4*m+1)*13^m * 2^(r+7*m) ∧
      ∀ F, (∀ x ∈ S, F x = Isolation.chain g m x) → poolCost {F} ≤ poolCost {Isolation.chain g m} → F = Isolation.chain g m :=
  ⟨testSet g m,test_fraction _ _,fun _ h hk => unique hg hb h hk⟩

end QGCT.Gap.PairTests.Isolation.Promise
