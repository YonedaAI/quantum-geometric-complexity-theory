module

public import QGCT.Masking.QueryVectorSelectors

/-!
# Every phase comparison on a line is determined by a bounded record
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

abbrev Record (n w k d : ℕ) :=
  Dictionary w k × Constraints n (w+k) × (Fin d → Fin n → Fin (w+k)) ×
    Finset (Fin d) × Bool

def read (C : Record n w k d) (g : BooleanFunction n) (x : BitString n) : ℂ :=
  phase g C.2.2.2.1 (panel C.1 C.2.2.1 (select C.1 C.2.1 x)) * phaseSign C.2.2.2.2

theorem phase_pack (Y : Dictionary w k) (b : I → Fin n → Fin (w+k))
    (i : I) {T : Finset I} (ht : #T ≤ d) :
    ∃ (a : Fin d → Fin n → Fin (w+k)) (P : Finset (Fin d)), ∀ g z,
      phase g T (panel Y b z) = phase g P (panel Y a z) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card T ≤ Fintype.card (Fin d) by simpa)
  let a := Function.extend e (fun t => b t.val) (fun _ => b i)
  have ha (t : T) : a (e t) = b t.val := e.injective.extend_apply _ _ _
  refine ⟨a,univ.image e,fun g z => ?_⟩
  unfold phase QGCT.Langlands.Arithmetic.walsh
  rw [prod_image e.injective.injOn,← T.prod_attach]
  apply prod_congr (by ext;simp)
  intro t _
  have he : panel Y a z (e t) = panel Y b z t.val := by
    funext l
    change Y.val z (a (e t) l) = _
    rw [ha]
    rfl
  simp [he]

variable [Fintype I]

theorem phase_vary (g : BooleanFunction n) (S : Finset I) (v : BitString n → R) :
    ∃ b : Bool, ∀ x, phase g S (v x) =
      phase g (S ∩ varyingSites v) (v x) * phaseSign b := by
  let T := S ∩ varyingSites v
  obtain ⟨b,hb⟩ := phase_const g (S \ T) (v (origin n))
  refine ⟨b,fun x => ?_⟩
  rw [← hb]
  unfold phase QGCT.Langlands.Arithmetic.walsh
  rw [← prod_sdiff (show T ⊆ S from inter_subset_left),mul_comm]
  apply congrArg (_ * ·)
  apply prod_congr rfl
  intro t ht
  have he : v x t = v (origin n) t := by
    by_contra hn
    exact (mem_sdiff.mp ht).2 (mem_inter.mpr ⟨(mem_sdiff.mp ht).1,
      mem_filter.mpr ⟨mem_univ _,x,hn⟩⟩)
  simp [he]

/-- On the selected line the number of varying sites in the other tuple
controls the whole description. All inactive sites contribute a single sign. -/
theorem Matched.phase_read {i : I} {u : R} {v : BitString n → R} {Y : Dictionary w k}
    (hm : Matched (line i u) v Y) (hd : #(varyingSites v) ≤ d)
    (S T : Finset I) (hi : i∈S) (f g : BooleanFunction n) :
    ∃ C : Record n w k d, ∀ x,
      phase f S (line i u x) = phase g T (v x) ↔ phaseSign (f x) = Fiber.read C g x := by
  obtain ⟨D,b,hb⟩ := hm.read
  obtain ⟨a,P,ha⟩ := phase_pack Y b i
    (show #(T ∩ varyingSites v) ≤ d from (card_le_card inter_subset_right).trans hd)
  obtain ⟨c,hc⟩ := phase_const f (S.erase i) u
  obtain ⟨e,he⟩ := phase_vary g T v
  refine ⟨(Y,D,a,P,e ^^ c),fun x => ?_⟩
  rw [phase_line f hi,hc,he,← hb,ha]
  change _ ↔ _ = _ * phaseSign (e ^^ c)
  rw [phaseSign_xor,← mul_assoc]
  constructor
  · intro h
    rw [← h,mul_assoc,← pow_two,phaseSign_sq,mul_one]
  intro h
  rw [h,mul_assoc,← pow_two,phaseSign_sq,mul_one]

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
