module

public import QGCT.Uniform.Cone
public import CslibFrontier.Computability.Machines.Turing.TM2.Computable
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Computable length scales

Convert between the two notions of computability on lengths. Iterating
a total clock with both the starting value and iteration count equal to
the input gives one computable scale eventually covering every fixed
number of propagation steps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Encoding Turing.MultiTapeTM

namespace QGCT.Uniform

theorem unary_iff {g : ℕ → ℕ} : IsComputable g encUnary encUnary ↔ Computable g := by
  refine ⟨fun h => h.computable computable_encUnary Primrec.list_length.to_comp
    (fun n => by simp [encUnary_apply]),fun h => ?_⟩
  have hb : IsComputable g encNat encNat := h.isComputable
  have hin : IsComputable (fun n : ℕ => n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.isComputable
  obtain ⟨_,ho,_⟩ := ComputableInOWithOutput.natToUnary
  exact ho.isComputable.comp (hb.comp hin)

namespace Cone

def scale (g : ℕ → ℕ) (n : ℕ) := g^[n] n

theorem scale_computable {g : ℕ → ℕ} (h : IsComputable g encUnary encUnary) :
    IsComputable (scale g) encUnary encUnary := by
  rw [unary_iff] at *
  have hstep : Computable₂ (fun (_ : ℕ) (r : ℕ × ℕ) => g r.2) :=
    (h.comp (Computable.snd.comp Computable.snd)).to₂
  apply (Computable.nat_rec Computable.id Computable.id hstep).of_eq
  intro n
  have he (m : ℕ) :
      Nat.rec (motive := fun _ => ℕ) n (fun _ v => g v) m = g^[m] n := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',← ih]
  exact he n

end Cone
end QGCT.Uniform
