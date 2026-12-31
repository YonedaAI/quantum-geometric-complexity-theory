module

public import QGCT.Triples.Escape
public import QGCT.Triples.FrontTags
public import QGCT.Relay.Growth

/-!
# A uniform comparison of two vertices on polynomially many tags
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Triples

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Consistency.Width
open QGCT.Cycles.CloudGeometry (Edge)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

open ComputableInPolyTime Filter
variable {φ : Formula}

def budget (a d m : ℕ) := a * (upper m + 1)^d + 1
def quota (a d m : ℕ) := 16 * budget a d m

theorem quota_time (a d : ℕ) : ComputableInPolyTime (quota a d) encUnary encUnary := by
  have hu : ComputableInPolyTime (fun m => upper m + 1) encUnary encUnary := by
    unfold upper delta
    fun_prop
  exact unary_mul' (const 16)
    (unary_add' (unary_mul' (const a) ((unary_pow d).comp hu)) (const 1))

theorem quota_bound (a d : ℕ) : ∀ᶠ m in atTop, 2*quota a d m+1 < 2^m := by
  apply PolynomiallyBounded.eventually_lt_two_pow (f:=fun m => 2*quota a d m+1)
  unfold quota budget upper delta
  fun_prop

variable (A : Test)

def differs (f : Word → Bool) (φ : Formula) (i : ℕ) :=
  f (A.word φ i true false) != f (A.word φ i false false)

def vote (f : Word → Bool) (a d : ℕ) (φ : Formula) :=
  let q := quota a d (size φ)
  decide (q < (List.range (2*q+1)).countP (differs A f φ))

theorem vote_time (hf : ComputableInPolyTime f encBits encBool) (a d : ℕ) :
    ComputableInPolyTime (vote A f a d) encCNF encBool := by
  have hg : ComputableInPolyTime (fun p : Formula × ℕ => differs A f p.1 p.2)
      (encProd encCNF encUnary) encBool :=
    (hf.comp (A.time true false)).bne (hf.comp (A.time false false))
  have hn := (quota_time a d).comp size_time
  have hs := unary_add' (unary_mul' (const 2) hn) (const 1)
  exact unary_lt' hn (countPWith hg id' (ComputableInPolyTime.range.comp hs))

theorem vote_iff (f : Word → Bool) (a d : ℕ) (φ : Formula) :
    vote A f a d φ = true ↔
      quota a d (size φ) < (Relay.population (quota a d (size φ)) (differs A f φ) true).card := by
  let q := quota a d (size φ)
  have he : ((List.range (2*q+1)).filter (differs A f φ)).toFinset =
      Relay.population q (differs A f φ) true := by
    ext
    simp [Relay.population]
  change decide (q < _) = true ↔ q < (Relay.population q _ true).card
  rw [decide_eq_true_eq,List.countP_eq_length_filter,←he,List.toFinset_card_of_nodup
    (List.nodup_range.filter _)]
end QGCT.Triples
