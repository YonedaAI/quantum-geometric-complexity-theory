module

public import QGCT.Contextual.Ceiling

/-!
# A large conditional Boolean cube

A price with a large singleton admits d wires which together retain
all but one unit of their maximum possible conditional charge. Every
Boolean reading of these wires costs at most one unit, even a reading
whose truth table is very biased. The unit can be chosen large
relative to any prescribed multiple of the cost of a gate.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Contextual

namespace QGCT.Entropy

variable {n b d : ℕ} (p : SubmodPrice n b) (N : ℕ) (G T : Pool n)

def objective := p.value T + N * p.radius G T
def Stationary : Prop := ∀ s, objective p N G T ≤ objective p N G (T ∪ s)

theorem minimize : ∃ t, objective p N G t ≤ objective p N G T ∧ Stationary p N G t := by
  obtain ⟨t, _, h⟩ := exists_min_image univ (objective p N G) ⟨T,mem_univ _⟩
  exact ⟨t, h _ (mem_univ _), fun _ => h _ (mem_univ _)⟩

variable {p N G T}

theorem Stationary.bound (h : Stationary p N G T) (s : Pool n) :
    N * p.radius G T ≤ p.gain T s + N * p.radius G (T ∪ s) := by
  specialize h s
  unfold objective at h
  rw [← p.gain_eq] at h
  omega

theorem Stationary.wires (h : Stationary p N G T) (hg : G.Nonempty) {k : ℕ} (hk : k ≤ d) :
    ∃ z : Fin k → BooleanFunction n, Set.range z ⊆ G ∧
      N * (k * p.radius G T) ≤ N * p.gain T (Set.range z) + k * (d * p.radius G T) ∧
      p.gain T (Set.range z) ≤ k * p.radius G T := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ?_, ?_, ?_⟩
    · rintro _ ⟨i,_⟩; exact Fin.elim0 i
    · simp
    · rw [p.gain_zero (by rintro _ ⟨i,_⟩; exact Fin.elim0 i)]
      exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨z,hz,hl,hu⟩ := ih (by omega)
    let S := Set.range z
    obtain ⟨x,hx,he⟩ := p.attain G (T ∪ S) hg
    have hj : p.gain T (insert x S) = p.gain T S + p.radius G (T ∪ S) := by
      rw [← he]
      simpa only [SubmodPrice.singleGain, Set.union_singleton] using p.gain_chain T S {x}
    have hm : p.radius G (T ∪ S) ≤ p.radius G T := by
      rw [← he]
      exact (p.gain_decrease Set.subset_union_left {x}).trans (p.le_radius G T hx)
    refine ⟨Fin.cons x z, ?_⟩
    rw [Fin.range_cons]
    refine ⟨Set.insert_subset hx hz, ?_, ?_⟩
    · rw [hj, Nat.succ_mul, Nat.succ_mul, Nat.mul_add, Nat.mul_add]
      have hu' : p.gain T S ≤ d * p.radius G T := hu.trans (Nat.mul_le_mul_right _ (by omega))
      change _ ≤ N * p.gain T S + _ at hl
      have := h.bound S
      omega
    · rw [hj,Nat.succ_mul]
      exact Nat.add_le_add hu hm

/-- If every local minimum has small radius, the price has a linear ceiling. -/
theorem condition (R : ℕ) (B : ∀ {m} (z : BitString n → BitString m) t,
    Stationary p N (post z) t → p.radius (post z) t ≤ R)
    (z : BitString n → BitString d) (hz : ∀ i, wire z i ∈ inputs n) :
    ∃ t, objective p N (post z) t ≤ N * (b + d * (R + 4*b)) ∧
      Stationary p N (post z) t := by
  induction d with
  | zero =>
    obtain ⟨t,ht,hm⟩ := minimize p N (post z) ∅
    have hp : p.value ∅ = 0 := Nat.eq_zero_of_le_zero
      ((p.mono (Set.empty_subset _)).trans p.free.le)
    refine ⟨t,ht.trans ?_,hm⟩
    simp only [objective, hp, zero_add, zero_mul, add_zero]
    exact Nat.mul_le_mul_left _ (empty_radius p z ∅)
  | succ d ih =>
    let u : BitString n → BitString d := fun x i => z x i.succ
    obtain ⟨t,ht,hm⟩ := ih u (fun i => hz i.succ)
    obtain ⟨s,hs,h'⟩ := minimize p N (post z) t
    refine ⟨s,hs.trans ?_,h'⟩
    have hu : p.radius (post z) t ≤ p.radius (post u) t + (R + 4*b) := by
      have hv : p.radius (post z) t ≤ 2*p.radius (post u) t + 4*b := radius_step p z (hz 0) t
      have := B u t hm
      omega
    unfold objective at ht ⊢
    rw [Nat.succ_mul, ← Nat.add_assoc b, Nat.mul_add N _ (R+4*b)]
    have hu' := Nat.mul_le_mul_left N hu
    rw [Nat.mul_add] at hu'
    omega

/-- A tuple whose joint price is large relative to all its Boolean readings. -/
structure Cube (p : SubmodPrice n b) (d : ℕ) where
  background : Pool n
  scale : ℕ
  read : BitString n → BitString d
  cheap : ∀ f ∈ post read, p.singleGain background f ≤ scale
  large : d * scale ≤ p.gain background (Set.range (wire read)) + scale

theorem find_cube (p : SubmodPrice n b) (d R : ℕ) (f : BooleanFunction n)
    (h : (d*d+1) * (b + n * (R + 4*b)) < p.value {f}) :
    ∃ c : Cube p d, R < c.scale := by
  let N := d*d+1
  have hn : 0 < N := Nat.succ_pos _
  by_cases B : ∀ {m} (z : BitString n → BitString m) t,
      Stationary p N (post z) t → p.radius (post z) t ≤ R
  · obtain ⟨t,ht,-⟩ := condition R B (id : BitString n → BitString n) (fun i => ⟨i,rfl⟩)
    have hr := p.le_radius _ t (show f ∈ post (id : BitString n → BitString n) from ⟨f,rfl⟩)
    have hh := p.mono (Set.singleton_subset_iff.mpr (Set.mem_insert f t))
    have he := p.gain_insert t f
    have ha := Nat.le_mul_of_pos_left (p.radius (post id) t) hn
    unfold objective at ht
    change N * _ < _ at h
    omega
  push Not at B
  obtain ⟨m,z,t,hs,hr⟩ := B
  obtain ⟨v,hv,hl,-⟩ := hs.wires (post_nonempty z) (le_refl d)
  let y : BitString n → BitString d := fun x i => v i x
  have hc : post y ⊆ post z := post_closed (fun i => hv (Set.mem_range_self i))
  refine ⟨⟨t, p.radius (post z) t, y, fun _ hf => p.le_radius _ _ (hc hf), ?_⟩, hr⟩
  change _ ≤ p.gain t (Set.range v) + _
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [Nat.mul_add]
  apply hl.trans
  apply Nat.add_le_add_left
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end QGCT.Entropy
