module

public import QGCT.Cycles.ProfileBypass

/-!
# At the baseline every original signal must survive the comparison stage
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Profiles

open Marking
variable {I K : Type*}

variable [Field K] {u v w : Data I K} {D : Tables α I}

def seed (x : Track I) (j : Option I) : K := if x=entry j then 1 else 0

def Pure (w : Data I K) :=
  ∀ i, ∃ c : K, ∀ j, seed (entry i) j=c*w (exit i) j

variable [Fintype I]

theorem only_merge (h : Mix S merge u v) (i : I) :
    ∃ a b : K, ∀ k, v (stop i) k=a*u (stop i) k+b*u (mid i) k := by
  obtain ⟨a,ha,hv⟩ := h (stop i)
  refine ⟨a (stop i),a (mid i),fun k => ?_⟩
  have he : ∑ z∈({stop i,mid i} : Finset (Track I)), a z*u z k=∑ z, a z*u z k := by
    apply sum_subset (subset_univ _)
    intro z _ hz
    suffices a z=0 by rw [this,zero_mul]
    by_contra hn
    have hg := congrArg Prod.fst (ha z hn)
    rcases z with _|j|j|j <;> simp [merge,Stage.tag,stop,mid] at hg hz
    · exact hz hg
    exact hz hg
  rw [hv,← he,sum_pair (by simp [stop,mid])]

theorem aux_alive (h : Mix S merge u v) (hp : Pure v) : u none none≠0 := by
  obtain ⟨c,hc⟩ := hp none
  intro hz
  have hv : v none none=0 := by
    apply h.vanish
    intro z he
    have hh := congrArg Prod.fst he
    rcases z with _|i|i|i <;> simp [Stage.tag,merge,stop,hz] at hh ⊢
  have he := hc none
  simp [seed,exit,entry,hv] at he

theorem merge_survives (h : Mix S merge u v) (hp : Pure v) (hg : Guarded u)
    (i : I) (hz : u (mid i) none=0) : ∃ c : K, ∀ k, seed (start i) k=c*u (mid i) k := by
  obtain ⟨a,b,he⟩ := only_merge h i
  obtain ⟨d,hd⟩ := hp (some i)
  change ∀ k, seed (start i) k=d*v (stop i) k at hd
  have hh : d*(a*u (stop i) none)=0 := by
    have ht := hd none
    rw [he,hz,mul_zero,add_zero] at ht
    simpa [seed,start,entry] using ht.symm
  have hk (k) : d*(a*u (stop i) k)=0 := by
    rcases mul_eq_zero.mp hh with h₁|h₂
    · rw [h₁,zero_mul]
    rcases mul_eq_zero.mp h₂ with h₁|h₃
    · rw [h₁,zero_mul,mul_zero]
    rw [hg i h₃ k,mul_zero,mul_zero]
  exact ⟨d*b,fun k => by rw [hd,he,mul_add,hk,zero_add,mul_assoc]⟩

variable [Nonempty I]

theorem exposed (ha : Mix S (compare D) seed u) (hb : Mix S freely u v) :
    (∀ i, v (start i) none=0) ∧ (∀ i, v (mid i) none=0) ∧
      (∀ i k, v (stop i) k=0) := by
  have hu (x : Track I) (hx : x≠none) : u x none=0 := by
    apply ha.vanish
    intro z he
    by_cases hz : z=none
    · subst z
      have hh := congrArg Prod.fst he
      rcases x with _|i|i|i <;> simp [Stage.tag,compare,start] at hx hh
    simp [seed,entry,hz]
  have hv (x : Track I) (hx : x≠none) : v x none=0 := by
    apply hb.vanish
    intro z he
    apply hu
    rintro rfl
    have hh := congrArg Prod.fst he
    rcases x with _|i|i|i <;> simp [Stage.tag,freely,mid] at hx hh
  refine ⟨fun i => hv _ (by simp [start]),fun i => hv _ (by simp [mid]),?_⟩
  intro i k
  apply hb.vanish
  intro z he
  have hz : z=stop i := by
    have hh := congrArg Prod.fst he
    rcases z with _|j|j|j <;> simp [Stage.tag,freely,mid,stop] at hh ⊢
    exact hh
  subst z
  apply ha.vanish
  intro z he'
  have hh := congrArg Prod.fst he'
  rcases z with _|j|j|j <;> simp [Stage.tag,compare,start,stop] at hh
  cases k <;> simp [seed,entry,start]

theorem survive {L : List I} (hn : L.Nodup) (ha : Mix S (compare D) seed u)
    (hb : Mix S freely u v) (hc : Evolves S (bypass L ++ [merge]) v w) (hp : Pure w) :
    ∀ i : I, ∃ c : K, ∀ k, seed (start i) k=c*v (mid i) k := by
  obtain ⟨hs,hm,ht⟩ := exposed ha hb
  rw [Evolves.append] at hc
  obtain ⟨z,hz,hw⟩ := hc
  rw [Evolves.single] at hw
  have hf : Fresh v L := fun i _ => ⟨hs i,ht i⟩
  have hg : Guarded v := fun i _ => ht i
  obtain ⟨_,hg',hmid⟩ := bypass_live hz hn hf (aux_alive hw hp)
  intro i
  obtain ⟨c,hc⟩ := merge_survives hw hp (hg' hg) i ((hmid i).zero (hm i))
  obtain ⟨d,hd⟩ := hmid i
  exact ⟨c*d,fun k => by rw [hc,hd,mul_assoc]⟩

end Profiles

end Switching

end QGCT.Cycles
