module

public import QGCT.Gap.IsolationBlock

/-!
# First fork witnesses with arbitrary exterior signals

The local six-row cofactor obstruction is independent
of all signals supplied elsewhere in the same network.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {e : Vertex ⊕ Fin r ≃ Fin n} {R : BitString r → Prop}
  {i j l h : Vertex} {p q : Row} {s t a b : BitString r}

variable {B : First P f e}

def First.Later (B : First P f e) (i j : Vertex) :=
  B.node i ≠ B.node j ∧ P.rank (B.node i) ≤ P.rank (B.node j)

def First.Early (B : First P f e) (i : Vertex) := ∃ j, Edge i j ∧ B.Later i j

def First.test (B : First P f e) (i : Vertex) (p : Row) :=
  B.node i (install e p (ground r))

theorem local_pair_ne : ∀ i j, Edge i j → i ≠ j := by decide

theorem local_or : ∀ i j, Edge i j → ∃ u v, seven (line u v) = false ∧
    seven (raise (line u v) i) = true ∧ seven (raise (line u v) j) = true := by decide

theorem First.separate (B : First P f e) (ht : P.Trimmed f) (hf : Shows e R f)
    (hg : Edge i j) : B.node i ≠ B.node j := by
  intro hn
  obtain ⟨u,v,hs,hi,hj⟩ := local_or i j hg
  have ha := install_along e (ground r) (base_pair i j)
  have hb := install_along e (ground r) (Along.symm (raise_only (point i) j))
  rw [raise_point] at hb
  have hc := install_along e (ground r) (Along.symm (raise_only (line u v) i))
  have hd := install_along e (ground r) (show Along j _ _ from raise_only (line u v) j)
  have hh := hf.eq _ hf.starting
  have hi' : seven (point i) = false := seven_unit _
  have hj' : seven (point j) = false := seven_unit _
  have he : seven (line i j) = true := hg
  exact incompatible ht (B.path i) (hn.symm ▸ B.path j) (by simp [local_pair_ne i j hg])
    ha hb hc hd (by simp [line,raise])
    (by simp [hh,he,hj']) (by simp [hh,he,hi']) (by simp [hh,hs,hi]) (by simp [hh,hs,hj])

theorem First.Later.fork (hl : B.Later i j) (ht : P.Trimmed f) :
    B.node i ∈ P.forks := by
  refine (B.terminal i).resolve_right ?_
  intro he
  obtain ⟨w,hw⟩ := B.used j (fun hn => hl.1 (he.trans hn.symm))
  obtain ⟨hg,ha⟩ := Net.mem_users.mp hw
  have hh := (P.lower hg ha).trans_le (ht.maximal hg)
  exact hh.not_ge ((congrArg P.rank he.symm).le.trans hl.2)

theorem First.Early.fork (hi : B.Early i) (ht : P.Trimmed f) : B.node i ∈ P.forks := by
  obtain ⟨j,_,hl⟩ := hi
  exact hl.fork ht

theorem First.Later.ignore (hl : B.Later i j) (ht : P.Trimmed f)
    (hp : Along j p q) (a : BitString r) :
    B.node i (install e p a) = B.node i (install e q a) :=
  (B.path j).ignores (hl.fork ht) hl.1 hl.2 (install_along e a hp)

theorem First.Later.raise (hl : B.Later i j) (ht : P.Trimmed f) (p : Row) :
    B.test i (PairTests.raise p j) = B.test i p := (hl.ignore ht (raise_only _ _) _).symm

theorem First.compare (B : First P f e) (ht : P.Trimmed f) (hf : Shows e R f)
    (hh : Along i p q) (he : seven p ≠ seven q) : B.test i p ≠ B.test i q :=
  (B.path i).root ht (install_along e _ hh) (by rwa [hf.eq _ hf.starting,hf.eq _ hf.starting])

theorem First.joint (ht : P.Trimmed f) (hf : Shows e R f) (h : B.node i = B.node j)
    (hh : ∀ u, p u ≠ q u → u = i ∨ u = j) (he : seven p ≠ seven q) :
    B.test i p ≠ B.test i q :=
  distinct_on_joint (x:=B.node i) (B.path i) (h.symm ▸ B.path j) ht (install_either e (ground r) hh)
    (by rwa [hf.eq _ hf.starting,hf.eq _ hf.starting])

theorem First.Early.point_ne (hi : B.Early i) (ht : P.Trimmed f) (hf : Shows e R f) :
    B.test i (point i) ≠ B.test i (ground 7) := by
  obtain ⟨j,hj,hl⟩ := hi
  have he : seven (line i j) = true := hj
  have hd : seven (point j) = false := seven_unit j
  have hh := B.compare ht hf (base_pair i j) (by simp [he,hd])
  have hg : PairTests.raise (ground 7) j = point j := by
    funext a; simp [PairTests.raise,ground,point]
  rw [← raise_point,hl.raise ht,← hg,hl.raise ht] at hh
  exact hh

def Frozen (e : Vertex ⊕ Fin r ≃ Fin n) (R : BitString r → Prop) (p : Row) (x : Wire n) :=
  ∀ a, R a → x (install e p a) = x (install e p (ground r))

theorem frozen_live (B : First P f e) (ht : P.Trimmed f) (hf : Shows e R f)
    (hh : Along i p q) (he : seven p ≠ seven q) : Frozen e R p (B.node i) := by
  intro a ha
  have h₁ := install_along e a hh
  have h₂ := install_along e (ground r) hh
  have h₃ := (B.path i).root ht h₁ (by rwa [hf.eq _ ha,hf.eq _ ha])
  exact (B.path i).orient h₁ h₂ h₃ (B.compare ht hf hh he) (by simp)

theorem Frozen.previous (hq : Frozen e R q (B.node i)) (ht : P.Trimmed f)
    (hl : B.Later i j) (hp : Along j p q) : Frozen e R p (B.node i) := by
  intro a ha
  rw [hl.ignore ht hp,hl.ignore ht hp (ground r)]
  exact hq _ ha

theorem First.Early.frozen (hi : B.Early i) (ht : P.Trimmed f) (hf : Shows e R f) :
    Frozen e R (ground 7) (B.node i) := by
  obtain ⟨j,hj,hl⟩ := hi
  have he : seven (line i j) = true := hj
  have hd : seven (point j) = false := seven_unit j
  have hh := frozen_live B ht hf (base_pair i j).symm (by simp [he,hd])
  exact hh.previous ht hl (by intro a ha; simpa [ground,point] using ha)

end QGCT.Gap.PairTests.Isolation
