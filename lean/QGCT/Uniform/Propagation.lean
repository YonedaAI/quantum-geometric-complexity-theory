module

public import QGCT.Uniform.Cone

/-!
# A universal swap escapes every computable light cone

No assumptions about the complexity of the amplitudes inside the cone
are used. The lower bound survives an arbitrary compact perturbation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM Filter Metric

namespace QGCT.Uniform

theorem Bursts.and_eventually {a b : ℕ → Prop} (ha : Bursts a) (hb : ∀ᶠ n in atTop, b n) :
    Bursts (fun n => a n ∧ b n) := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp hb
  intro t
  obtain ⟨M,hM,h⟩ := ha (max s t)
  exact ⟨M,le_trans (le_max_right _ _) hM,fun n hn hn' =>
    ⟨h n hn hn',hs n ((le_max_left _ _).trans (hM.trans hn))⟩⟩

theorem Cone.hard_subset {Q : Set Word} (hq : Q ∈ P encBits) (hi : Q.Infinite) :
    ∃ A ⊆ Q, IsDecidable A encBits ∧ A ∉ P encBits := by
  refine ⟨Q ∩ Palette.cell 2 0,Set.inter_subset_left,
    (isDecidable_of_mem_P hq).inter (Palette.cell_decidable _ _),fun hp => ?_⟩
  obtain ⟨x,⟨_,hx⟩,hy⟩ := Palette.hit (i := 1) (m := 2) (by decide) hp
    (Palette.hit_infinite (by decide) hq hi)
  exact Nat.zero_ne_one ((show Palette.color 2 x = 0 from hx).symm.trans hy)

theorem Universal.far_windows (U : Universal) {g : ℕ → ℕ}
    (hg : IsComputable g encUnary encUnary) :
    Bursts (fun j => Cone.Far g (U.pair (j,false)) (U.pair (j,true))) := by
  obtain ⟨Q,hq,hi,hf⟩ := Cone.escape hg
  obtain ⟨A,ha,hd,hp⟩ := Cone.hard_subset hq hi
  apply ((U.loud A hd hp).and_eventually (U.quiet _ hq)).mono
  rintro j ⟨⟨hx,hy⟩,he⟩
  exact hf _ (ha hx) _ (he.mp (ha hx)) (fun h => hy (h ▸ hx))

def ket (x : Word) : Hilbert := lp.single 2 x 1

@[simp] theorem ket_self (x : Word) : ket x x = 1 := lp.single_apply_self _ _ _
@[simp] theorem ket_norm (x : Word) : ‖ket x‖ = 1 := by
  rw [ket,lp.norm_single (by norm_num),norm_one]

def TailBound (V : Operator) (g : ℕ → ℕ) (c : ℝ) :=
  ∀ x y : Word, g x.length < y.length → ‖V (ket x) y‖ ≤ c

theorem evolution_entry (e : Pairs) (j : ℕ) (b : Bool) :
    evolution e (ket (e (j,b))) (e (j,!b)) = 1 := by simp

theorem entry_le (T : Operator) (x y : Word) : ‖T (ket x) y‖ ≤ ‖T‖ := by
  refine (lp.norm_apply_le_norm (by norm_num) (T (ket x)) y).trans ?_
  simpa using T.le_opNorm (ket x)

theorem Universal.cone_distance (U : Universal) {g : ℕ → ℕ}
    (hg : IsComputable g encUnary encUnary) {V : Operator} {c : ℝ} (hv : TailBound V g c) :
    1-c ≤ essential (evolution U.pair - V) := by
  by_contra! he
  obtain ⟨K,hk,hK⟩ := (infDist_lt_iff ⟨_,zero_compact⟩).mp he
  rw [dist_eq_norm] at hK
  have h (b : Bool) := (port_infinity U.pair b).eventually (compact_tail hk (sub_pos.mpr hK))
  obtain ⟨j,hj,hf,ht⟩ := ((U.far_windows hg).often.and_eventually ((h false).and (h true))).exists
  have hi : ∃ b : Bool, g (U.pair (j,b)).length < (U.pair (j,!b)).length := by
    rcases hj with h'|h'
    · exact ⟨false,h'.2⟩
    exact ⟨true,h'.2⟩
  obtain ⟨b,hb⟩ := hi
  let x := U.pair (j,b)
  let y := U.pair (j,!b)
  have hh : ‖K (ket x) y‖ < 1-c-‖evolution U.pair-V-K‖ := by
    cases b
    · exact ht _ (ket_norm _).le
    exact hf _ (ket_norm _).le
  have ho := entry_le (evolution U.pair-V-K) x y
  change ‖evolution U.pair (ket x) y - V (ket x) y - K (ket x) y‖ ≤ _ at ho
  have h₁ := norm_le_norm_sub_add (evolution U.pair (ket x) y) (V (ket x) y)
  have hu : ‖evolution U.pair (ket x) y‖ = 1 := by rw [show evolution U.pair (ket x) y = 1 from evolution_entry _ _ _,norm_one]
  rw [hu] at h₁
  linarith only [h₁,ho,hh,show ‖V (ket x) y‖ ≤ c from hv x y hb,
    norm_le_norm_sub_add (evolution U.pair (ket x) y - V (ket x) y) (K (ket x) y)]

end QGCT.Uniform
