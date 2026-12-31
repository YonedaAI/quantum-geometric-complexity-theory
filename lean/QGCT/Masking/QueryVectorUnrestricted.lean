module

public import QGCT.Masking.QueryVectorGuard

/-!
# Unrestricted coherent measurements under a hidden switch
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

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

theorem incidence_one {L : I → BitString p} {f : I → Bool} {U : BitString p → I → Bool}
    (h : Disjoint L f U) (i : I) : #{y | U y i ≠ f i} ≤ 1 := by
  apply (card_le_card (t:={L i}) _).trans (card_singleton _).le
  exact fun y hy => mem_singleton.mpr (by_contra fun hn => (mem_filter.mp hy).2 (h y i hn))

theorem coherent_variation (E : Experiment m t) (p : ℕ) :
    Variation p E.accept (8*(t:ℝ)^2) := by
  intro L f U V hU hV
  have he := E.indexed (incidence_one hU)
  have hg := E.indexed (incidence_one hV)
  rw [sum_sub_distrib,abs_sub_comm] at he
  rw [sum_sub_distrib] at hg
  exact (abs_sub_le _ (∑ _ : BitString p, E.accept f) _).trans
    ((add_le_add he hg).trans_eq (by norm_num;ring))

theorem unrestricted (J : Encoder n j) (U V : Payload j)
    (R : Reader (BitString m) (n+(j+p)) j c) (E : Experiment m t) :
    |R.observed ((J.extend p).write U) E.accept -
      R.observed ((J.extend p).write V) E.accept| / (2^(n+(j+p)))^c ≤
        8*c*t^2/2^p := by
  apply (guard J U V (coherent_variation E p) R).trans_eq
  ring

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
