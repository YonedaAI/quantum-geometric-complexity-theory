module

public import QGCT.Deletion.Robust
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Polynomial closure and the cost of one numeric address
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

open ComputableInPolyTime

theorem charge (v : ℕ) : (block v).length = 16*v.size + 21 := by
  simp [block,QGCT.Deletion.pair,Nat.size_eq_bits_len]
  omega

theorem block_time : ComputableInPolyTime block encUnary encBits := by
  have hp : ComputableInPolyTime (fun v => [QGCT.Deletion.pair v]) encNat encCNF := by
    change ComputableInPolyTime (fun v => [[(v,true), (v,false)]]) encNat
      (encList (encList (encProd encNat encBool)))
    fun_prop
  refine (hp.comp unary_to_binary).of_enc_eq (fun v => ?_)
  simp only [block,encCNF,encList_cons,encList_nil,List.append_nil,Turing.MultiTapeTM.encBits_apply,Function.comp_apply]


/-- Count the yes votes from a finite list of tagged inputs. -/
def count (f : Word → Bool) (x : Word) (n : ℕ) :=
  (List.range (2*n+1)).countP fun j => f (block j ++ x)

def vote (d : ℕ) (f : Word → Bool) (x : Word) :=
  let n := (x.length+1)^d
  decide (n < count f x n)

/-- Closure of the polynomial class under a polynomial number of tagged votes. -/
theorem vote_time (d : ℕ) {f : Word → Bool} (hf : ComputableInPolyTime f encBits encBool) :
    ComputableInPolyTime (vote d f) encBits encBool := by
  have hg : ComputableInPolyTime (fun p : Word × ℕ => f (block p.2 ++ p.1))
      (encProd encBits encUnary) encBool :=
    hf.comp (bitsAppend (block_time.comp (snd _ _)) (fst _ _))
  have hn : ComputableInPolyTime (fun x : Word => (x.length+1)^d) encBits encUnary := by
    exact (unary_pow d).comp (by fun_prop)
  have hs : ComputableInPolyTime (fun x : Word => 2*(x.length+1)^d+1) encBits encUnary := by
    fun_prop
  have h : ComputableInPolyTime (fun x : Word => count f x ((x.length+1)^d)) encBits encUnary :=
    countPWith hg id' (ComputableInPolyTime.range.comp hs)
  exact unary_lt' hn h
end QGCT.Deletion
