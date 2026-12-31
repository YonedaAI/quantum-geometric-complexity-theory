module

public import QGCT.Cycles.SatCloudPermit

/-!
# Reducing point indicators modulo dense positives

The retained branch saves a degrees in the current long name and
uses one extra certificate address. Off that branch the violated
clauses are certified by the common set of short names.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Census

namespace Interpolate
variable {x y u v : Word} {a s j : ℕ} {g h : Word → Bool}

variable {τ : ℕ → Bool} {w : Word} {l : Literal ℕ}

def Fits (τ : ℕ → Bool) (a d : ℕ) (x : Word) (g : Word → Bool) :=
  Save x.length (a*d) g ∧
    ∀ y : Word, y.length = x.length → g y ≠ point x y → Permit τ a d y

theorem split_length (s : ℕ) (hz : y.length = s+t) :
    ∃ u v : Word, u.length = s ∧ v.length = t ∧ y = u ++ v :=
  ⟨y.take s,y.drop s,by simp [hz],by simp [hz],(List.take_append_drop ..).symm⟩

theorem Fits.short (hg : Fits τ a d x g) (hl : l ∈ clause w) (he : Short τ a l) :
    Fits τ a d (delimit w ++ x) (block (delimit w).length (point (delimit w)) g) := by
  let A := delimit w
  refine ⟨?_,fun z hz hne => ?_⟩
  · rw [List.length_append]
    simpa only [zero_add] using (save_any A.length (point A)).block hg.1
  rw [List.length_append] at hz
  obtain ⟨u,v,hu,hv,rfl⟩ := split_length _ hz
  rw [point_eval _ _ _ _ hu,← hu,block_eval] at hne
  by_cases he' : u = delimit w
  · subst u
    exact (hg.2 v hv (fun hh => hne (by rw [hh]))).short hl he
  have hp : point (delimit w) u = 0 := decide_eq_false he'
  exact (hne (by rw [hp,zero_mul,zero_mul])).elim

def fork (A : Word) (G g h : Word → Bool) (y : Word) :=
  block A.length G g y + block A.length (fun u => G u + point A u) h y

theorem fork_save {G : Word → Bool} (hG : Save w.length a G)
    (hg : Save n (a*d) g) (hh : Save n (a*(d+1)) h) :
    Save (w.length+n) (a*(d+1)) (fork w G g h) := by
  have he := hG.block hg
  rw [Nat.add_comm a,← Nat.mul_succ] at he
  have ht := (save_any w.length (fun u => G u + point w u)).block hh
  rw [zero_add] at ht
  exact he.add ht

theorem Fits.fork {G : Word → Bool} (hg : Fits τ a d x g) (hh : Fits τ a (d+1) x h)
    (hl : l ∈ clause w) (he : Literal.eval τ l = true)
    (hG : Save (delimit w).length a G) (ho : G (delimit w) = 1)
    (hP : ∀ u : Word, u.length = (delimit w).length → G u = 1 → u ≠ delimit w →
        ∃ p : Word, u = delimit p ∧ ∃ c ∈ clause p, Short τ a c) :
    Fits τ a (d+1) (delimit w ++ x) (Interpolate.fork (delimit w) G g h) := by
  refine ⟨by rw [List.length_append];exact fork_save hG hg.1 hh.1,fun z hz hne => ?_⟩
  rw [List.length_append] at hz
  obtain ⟨u,v,hu,hv,rfl⟩ := split_length _ hz
  rw [Interpolate.fork,point_eval _ _ _ _ hu,← hu,block_eval,block_eval] at hne
  by_cases ht : u = delimit w
  · subst u
    have hp : point (delimit w) (delimit w) = 1 := decide_eq_true rfl
    rw [ho,hp,BooleanRing.add_self,zero_mul,add_zero,one_mul,one_mul] at hne
    exact (hg.2 v hv hne).extra hl he
  have hp : point (delimit w) u = 0 := decide_eq_false ht
  rw [hp,zero_mul,add_zero] at hne
  have hG' : G u = 1 := by
    by_contra h0
    have hz : G u = 0 := Bool.eq_false_iff.mpr h0
    exact hne (by rw [hz,zero_mul,zero_mul,zero_add])
  obtain ⟨p,rfl,c,hc,hs⟩ := hP u hu hG' ht
  apply Permit.short _ hc hs
  by_cases hx : g v = point x v
  · exact hh.2 v hv (fun hh' => hne (by rw [hx,hh',BooleanRing.add_self]))
  exact (hg.2 v hv hx).mono (by omega)


theorem choose_fork (hg : Fits τ a d x g) (hh : Fits τ a (d+1) x h)
    (hl : l ∈ clause w) (he : Literal.eval τ l = true) (ha : 2^a ≤ l.1) :
    ∃ G, Fits τ a (d+1) (delimit w ++ x) G := by
  obtain ⟨G,hG,ho,hP⟩ := (cut_clause hl ha τ).delimit.realize
  refine ⟨_,hg.fork hh hl he hG ho (fun u hu ht hne => ?_)⟩
  obtain ⟨p,_,rfl,hp⟩ := hP _ hu ht
  exact ⟨p,rfl,hp.resolve_left (fun hs => hne (by rw [hs]))⟩

theorem interpolate (a d : ℕ) (x : Word) (he : CNF.eval τ (formula x) = true) :
    ∃ g, Fits τ a d x g := by
  cases d with
  | zero => exact ⟨point x,save_any ..,fun _ _ hn => (hn rfl).elim⟩
  | succ d =>
    by_cases hd : dropDelimited x = []
    · refine ⟨_,save_zero ..,fun y _ hh => ?_⟩
      have hy : y = x := by
        by_contra hn
        exact hh (decide_eq_false hn).symm
      rw [hy]
      exact permit_tail hd he a d
    have hx := QGCT.Deletion.full hd
    rw [hx,parse_cons] at he
    have hh := List.all_eq_true.mp he
    have ht : CNF.eval τ (formula (dropDelimited x)) = true :=
      List.all_eq_true.mpr (fun C hC => hh _ (List.mem_cons_of_mem _ hC))
    obtain ⟨l,hl,he'⟩ := List.any_eq_true.mp (hh _ List.mem_cons_self)
    obtain ⟨g,hg⟩ := interpolate a (d+1) (dropDelimited x) ht
    rw [hx]
    by_cases ha : l.1 < 2^a
    · exact ⟨_,hg.short hl ⟨ha,he'⟩⟩
    obtain ⟨h,hh'⟩ := interpolate a d (dropDelimited x) ht
    exact choose_fork hh' hg hl he' (le_of_not_gt ha)
termination_by x.length
decreasing_by all_goals exact length_dropDelimited_lt (by rintro rfl;exact hd rfl)

end Interpolate

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
