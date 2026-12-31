module

public import QGCT.Masking.QueryProfileMix

/-!
# Profiles for mixed budgets of arithmetic and physical observations

A profile gives a pointwise upper bound on the two costs and a large
family of tables that satisfy all the same comparisons pairwise.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

structure Profile (α : ℝ) (U : ℕ → Set ℕ) (M : Magnitude.Tests) : Prop where
  transfer : Transfer α U M
  lower : Lower α U M

theorem Profile.union (h : Profile α U M) (k : Profile α V N) :
    Profile α (Joint.union U V) (pair M N) :=
  ⟨(h.transfer.weaken (N := pair M N) (V := U) (fun _ => Set.Subset.rfl)
    (fun _ _ _ hh => hh.1)).union
      (k.transfer.weaken (fun _ => Set.Subset.rfl) (fun _ _ _ hh => hh.2)),h.lower.combine k.lower⟩

theorem Transfer.seen (ha : 0 < α) (hl : α ≤ 1) (hb : 2 ≤ b) (hs : Mixed.Sees W b M) :
    Transfer α (Mixed.admitted W (adjust α b)) M := by
  apply Transfer.power
  intro c hc he
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  exact at_moment ha hl hb ((admitted_iff ha (by linarith : 0 ≤ b)).mp he) hs

theorem Profile.entries (ha : 0 < α) (hl : α ≤ 1) (hb : 2 ≤ b)
    (hw : Mixed.high_capped W (adjust α b)) :
    Profile α (Mixed.admitted W (adjust α b)) (Mixed.Reads W b) := by
  refine ⟨Transfer.seen ha hl hb ?_,(Fusion.entries ha hl hb hw).lower⟩
  exact Eventually.of_forall fun _ _ _ h d c hc =>
    Cycles.Close.double (fun xs => (Cycles.normalize ..).mp (h d c hc xs))

theorem Profile.transcripts (ha : 0 < α) (hl : α ≤ 1) (hb : 2 ≤ b)
    (hw : Mixed.PrefixSmall W (adjust α b)) (ht : Mixed.Probes W b M) :
    Profile α (Mixed.admitted (Mixed.down W) (adjust α b)) M :=
  ⟨Transfer.seen ha hl hb ht.sees,(Fusion.transcripts ha hl hb hw ht).lower⟩

theorem Profile.physical {L B : ℝ} (ha : 0 < α) (hl : α ≤ 1) (hb : 2 ≤ b)
    (hw : Mixed.PrefixSmall W (adjust α b)) (hL : 2 ≤ L) (hB : 1 ≤ B) :
    Profile α (Mixed.admitted (Mixed.doubled W) (adjust α b))
      (Mixed.coherent W (Mixed.physical L B) b) :=
  ⟨Transfer.seen ha hl hb ((Mixed.physical_parity W hL hB).sees b),
    (Fusion.physical ha hl hb hw hL hB).lower⟩

theorem Profile.supported (ha : 0 < α) (hl : α ≤ 1) (hq : Sparsify.Geometric Q a)
    (ha' : 1 ≤ a) (hb : 2 ≤ b) (hw : Mixed.PrefixSmall W (adjust α (Real.sqrt a*b))) :
    Profile α (Mixed.admitted (Mixed.doubled W) (adjust α (Real.sqrt a*b))) (Joint.sparse W Q b) := by
  refine ⟨?_,sparse_lower ha hl hq ha' hb hw⟩
  apply Transfer.power
  intro c hc he
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rw [admitted_iff ha (by positivity),mul_pow,Real.sq_sqrt (by positivity)] at he
  exact at_support ha hl hq hb he

theorem Profile.unrestricted (α : ℝ) (hb : 2 ≤ b) (hw : ∀ n t, ∀ c ∈ W n t, c ≤ j) :
    Profile α (Joint.active W) (Joint.full W b) := by
  refine ⟨?_,(Fusion.unrestricted α hb hw).lower⟩
  apply (Transfer.low (W := Mixed.doubled W) (j := j)
    (fun _ hp _ => at_full α hb hp)).weaken _ (fun _ _ _ hh => hh)
  rintro n d ⟨c,⟨t,ht,hc⟩,hp⟩
  exact ⟨c,hp,hw n t c hc,t,ht,hc⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
