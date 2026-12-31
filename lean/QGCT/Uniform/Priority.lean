module

public import QGCT.Uniform.Search

/-!
# A computable schedule with no promise of eventual availability

At time n at most one request j ≤ n is served. A request may be
permanently unavailable. Every request available infinitely often
is served once and the chosen indices tend to infinity. The fallback
index n+1 is never credited as a service.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Filter
open scoped Classical

namespace QGCT.Uniform.Priority

abbrev State := ℕ × List ℕ
variable (p : ℕ × ℕ → Prop)

def ready (s : State) (j : ℕ) :=
  s.1 < j ∨ (j ∉ s.2 ∧ p (s.1,j))

theorem selector (hp : ComputablePred p) : ∃ g : State → ℕ, Computable g ∧
    ∀ s, ready p s (g s) ∧ ∀ j < g s, ¬ ready p s j := by
  have hr : ComputablePred (Function.uncurry (ready p)) := by
    have hm : ComputablePred (fun z : State × ℕ => z.2 ∈ z.1.2) := by
      have he : ComputablePred (Function.uncurry (fun (z : State × ℕ) i => z.2 = i)) :=
        ComputablePred.eq (Computable.snd.comp Computable.fst) Computable.snd
      apply (ComputablePred.exists_mem_list he
        (Computable.snd.comp Computable.fst)).of_eq
      intro z
      simp
    exact (ComputablePred.nat_lt (Computable.fst.comp Computable.fst) Computable.snd).or
      (ForMathlib.ComputablePred.and hm.not (hp.comp
        ((Computable.fst.comp Computable.fst).pair Computable.snd)))
  apply Search.choice (p := fun s k => ready p s k ∧ ∀ j < k, ¬ready p s j)
  · have hnot : ComputablePred (Function.uncurry (fun (z : State × ℕ) j =>
        ¬ready p z.1 j)) :=
      hr.not.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
    exact ForMathlib.ComputablePred.and hr (ComputablePred.forall_lt hnot Computable.snd)
  intro s
  have he : ∃ j, ready p s j := ⟨s.1+1,Or.inl (Nat.lt_succ_self _)⟩
  exact ⟨Nat.find he,Nat.find_spec he,fun _ hj => Nat.find_min he hj⟩

variable (g : State → ℕ)

def update (s : State) :=
  if g s ≤ s.1 then g s :: s.2 else s.2

def past (n : ℕ) := Nat.rec (motive := fun _ => List ℕ) [] (fun i l => update g (i,l)) n
def pick (n : ℕ) := g (n,past g n)

theorem pick_effective (hg : Computable g) : Computable (pick g) := by
  have hu : Computable (update g) := by
    apply ((ComputablePred.nat_le hg Computable.fst).decide.cond
      (Primrec.list_cons.to_comp.comp hg Computable.snd) Computable.snd).of_eq
    intro s
    simp [update]
  have he : Computable (past g) :=
    Computable.nat_rec Computable.id (Computable.const []) (hu.comp Computable.snd).to₂
  exact hg.comp (Computable.id.pair he)

theorem mem_past (j n : ℕ) :
    j ∈ past g n ↔ ∃ t < n, pick g t = j ∧ j ≤ t := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    change j ∈ (if pick g n ≤ n then pick g n :: past g n else past g n) ↔ _
    rw [Nat.exists_lt_succ_right]
    by_cases h : pick g n ≤ n
    · rw [ite_eq_left h,List.mem_cons,ih]
      grind
    rw [ite_eq_right h,ih]
    grind

theorem schedule (hp : ComputablePred p) :
    ∃ a : ℕ → ℕ, Computable a ∧ Tendsto a atTop atTop ∧
      Set.InjOn a {n | a n ≤ n} ∧ (∀ n, a n ≤ n → p (n,a n)) ∧
      (∀ j, (∃ᶠ n in atTop, p (n,j)) → ∃ n, j ≤ n ∧ a n = j) := by
  obtain ⟨f,hf,hs⟩ := selector p hp
  have ho (n : ℕ) (h : pick f n ≤ n) :
      pick f n ∉ past f n ∧ p (n,pick f n) := (hs (n,past f n)).1.resolve_left (not_lt.mpr h)
  have hn (j : ℕ) : ∀ᶠ n in atTop, pick f n ≠ j := by
    by_cases he : ∃ t, pick f t = j ∧ j ≤ t
    · obtain ⟨t,ht,hl⟩ := he
      filter_upwards [eventually_gt_atTop t] with n htn
      intro h
      apply (ho n (by omega)).1
      rw [h,mem_past]
      exact ⟨t,htn,ht,hl⟩
    filter_upwards [eventually_ge_atTop j] with n hj
    exact fun h => he ⟨n,h,hj⟩
  have ht : Tendsto (pick f) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    have hu := (eventually_all_finite (Set.finite_Iio k)).mpr (fun j _ => hn j)
    filter_upwards [hu] with n h
    exact le_of_not_gt fun h' => h (pick f n) h' rfl
  have unique {m n : ℕ} (hm : pick f m ≤ m) (hn : pick f n ≤ n) (he : pick f m = pick f n) :
      ¬ m < n := fun h => (ho n hn).1 ((mem_past f _ n).mpr ⟨m,h,he,he ▸ hm⟩)
  refine ⟨pick f,pick_effective _ hf,ht,?_,fun n h => (ho n h).2,fun j hj => ?_⟩
  · exact fun _ hm _ hn he => le_antisymm (not_lt.mp (unique hn hm he.symm))
      (not_lt.mp (unique hm hn he))
  obtain ⟨n,hp',hjn⟩ := (hj.and_eventually (ht.eventually (eventually_gt_atTop j))).exists
  have hd : ¬ready p (n,past f n) j := (hs (n,past f n)).2 j hjn
  have hm : j ∈ past f n := Classical.byContradiction fun h => hd (Or.inr ⟨h,hp'⟩)
  obtain ⟨t,_,he,hl⟩ := (mem_past _ _ _).mp hm
  exact ⟨t,hl,he⟩

end QGCT.Uniform.Priority
