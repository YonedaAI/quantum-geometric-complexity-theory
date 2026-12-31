module

public import QGCT.Gap.GuardXorTie

/-!
# A strict order obstruction for a one-gate XOR saving

At a tie between the two signs, a saving needs an ordered
pair of residual signals that are each available in both
polarities in an optimal computation of the corresponding
sign. The two signals cannot be identical.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Toggle

open BooleanSemantics
open QGCT.Gap.PairTests.Isolation.Xor (orient)

variable {p : Program signature (r+1) k} {a : BitString r} {w : Wire (r+1)}
  {c : Bool} {x y : Wire r} {ρ : BitString r → BitString n}


def PairAt (g : Wire r) (U : Pool r) (u : Wire r) : Prop :=
  ¬Static u ∧ ∃ q : Program signature r (poolCost (insert g U)),
    insert g U ⊆ available interpretation q ∧
      u ∈ available interpretation q ∧ Bool.not ∘ u ∈ available interpretation q

def Compatible (g : Wire r) (U : Pool r) : Prop :=
  ∃ u v, PairAt g U u ∧ PairAt (Bool.not ∘ g) U v ∧ u < v

theorem rising_nonstatic (h : Rising (Bool.not ∘ w)) : ¬Static w := by
  rintro ⟨b,rfl⟩
  exact h.ne rfl

theorem paired (hg : ¬Static g) (hp : solved g U p) (hk : k ≤ baseline g U + 3)
    (hw : w ∈ flipped p) (hs : ¬Static w) (c : Bool) :
    PairAt (orient c g) U ((Bool.not ∘ w) ∘ Xor.pin c) := by
  obtain ⟨he,q,hq,hv,_⟩ := optimal_projection hg hp hk c
  obtain ⟨hl,ha,hb⟩ := hv _ hw hs
  unfold PairAt
  rw [he]
  refine ⟨?_,q,hq,hb,?_⟩
  · rintro ⟨b,hh⟩
    apply hl
    intro s
    simpa using (congrFun hh s).trans (congrFun hh (ground r)).symm
  rwa [show Bool.not ∘ (Bool.not ∘ w) ∘ Xor.pin c = w ∘ Xor.pin c by funext x; simp]

theorem compatible (hg : ¬Static g) (hp : solved g U p) (hk : k ≤ baseline g U + 3) :
    Compatible g U := by
  obtain ⟨w,hw,hr⟩ := rising hg (p:=p) (hp (Set.mem_insert _ _))
  have hh := paired hg hp hk hw (rising_nonstatic hr)
  have h₀ := hh false
  have h₁ := hh true
  rw [Xor.orient_zero] at h₀
  rw [show orient true g = Bool.not ∘ g by funext x; simp [orient]] at h₁
  exact ⟨_,_,h₀,h₁,hr⟩

theorem negative_upper (g : Wire r) (U : Pool r) :
    poolCost (Xor.pending g U 1) ≤ poolCost (insert (Bool.not ∘ g) U) + 4 := by
  obtain ⟨p,hp⟩ := poolCost_spec (insert (Bool.not ∘ g) U)
  obtain ⟨q,hq,_⟩ := compare_forward hp
  have hh : high (Bool.not ∘ g) ∈ available interpretation q :=
    hq (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨t,ht,hv,_⟩ := Slices.Full.append q .not (fun _ => high (Bool.not ∘ g)) (fun _ => hh)
  obtain ⟨z,hz,hz',_⟩ := join_wire t (ht (hq (Set.mem_insert _ _))) hv
  have he : maskParity g 1 = joinBit (low (Bool.not ∘ g))
      (applyGate Op.not (fun _ => high (Bool.not ∘ g))) := by
    funext x
    change (x 0 ^^ g (Fin.tail x)) =
      ((x 0 && !(g (Fin.tail x))) || !(x 0 || !(g (Fin.tail x))))
    cases x 0 <;> cases g (Fin.tail x) <;> rfl
  apply poolCost_le z
  refine Set.insert_subset (he.symm ▸ hz') ?_
  rintro _ ⟨u,hu,rfl⟩
  exact hz (ht (hq (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨u,hu,rfl⟩))))

theorem upper (hg : ¬Static g) (U : Pool r) :
    poolCost (Xor.pending g U 1) ≤ baseline g U + 4 := by
  rw [baseline,← min_add_add_right]
  exact le_min (Xor.joint hg 1 U).2 (negative_upper g U)

theorem exact_of (hg : ¬Static g)
    (h : poolCost (insert g U) = poolCost (insert (Bool.not ∘ g) U) → ¬Compatible g U) :
    poolCost (Xor.pending g U 1) = baseline g U + 4 := by
  refine le_antisymm (upper hg U) ?_
  by_contra! hn
  obtain ⟨p,hp⟩ := poolCost_spec (Xor.pending g U 1)
  have hk : poolCost (Xor.pending g U 1) ≤ baseline g U + 3 := by omega
  exact h (tie hg hp hk) (compatible hg hp hk)

theorem exact_unequal (hg : ¬Static g)
    (h : poolCost (insert g U) ≠ poolCost (insert (Bool.not ∘ g) U)) :
    poolCost (Xor.pending g U 1) = baseline g U + 4 :=
  exact_of hg fun he => (h he).elim

end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
