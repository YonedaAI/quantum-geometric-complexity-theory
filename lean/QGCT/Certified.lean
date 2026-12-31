module

public import QGCT.NameGrowth.Price
public import QGCT.WalshGap.Quantitative
public import QGCT.Quantum.SatDensityTop
public import QGCT.Triples.Transfer
public import QGCT.Consistency.Duplicate
public import QGCT.Consistency.CircuitFloor
public import QGCT.Fourth.Horizon
public import QGCT.Consistency.SignalCost
public import QGCT.Consistency.Persistent
public import QGCT.Walsh.Combined
public import QGCT.Frames.Criterion
public import QGCT.WalshComplex.Model
public import QGCT.Relay.Dichotomy

/-! # SAT transfer stated entirely in the language of the dependencies -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace YonedaAI
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Filter
open scoped Classical

theorem sat_transfer (K : Type*) [Field K] :
    P encBits ≠ NP encBits ↔
    Tendsto (fun n : ℕ =>
      (Matrix.of (fun i j : Fin (n+1) =>
        if ∃ a : Fin i.val, ∀ x : List Bool, x.length ≤ j.val →
            (pIndexed (a.val,x) = true ↔ cnfDecoder.decode x ∈ SAT)
        then (1 : K) else 0)).rank) atTop atTop := by
  have h := QGCT.Prefix.sat_rank K
  unfold QGCT.Prefix.grid QGCT.Prefix.Fits QGCT.Prefix.Matches at h
  simp only [QGCT.Prefix.sat_language] at h
  exact h

theorem finite_catalog (i : ℕ) (hi : i+1 < 2^161) :
    ∃ x : List Bool, x.length ≤ 4 ∧
      ¬ (pIndexed (i,x) = true ↔ cnfDecoder.decode x ∈ SAT) := by
  by_contra! h
  have hf : QGCT.Prefix.Fits QGCT.Prefix.sat (i+1) 4 := by
    refine ⟨⟨i, Nat.lt_succ_self _⟩, ?_⟩
    intro x hx
    rw [QGCT.Prefix.sat_language]
    exact h x hx
  exact hi.not_ge (QGCT.First.four_lower.trans
    ((QGCT.Prefix.cutoff_le _ _ _).mpr hf))

theorem finite_rank (K : Type*) [Field K] :
    ∀ᶠ n : ℕ in atTop, 3 ≤
      (Matrix.of (fun i j : Fin (n+1) =>
        if ∃ a : Fin i.val, ∀ x : List Bool, x.length ≤ j.val →
            (pIndexed (a.val,x) = true ↔ cnfDecoder.decode x ∈ SAT)
        then (1 : K) else 0)).rank := by
  have h := QGCT.First.eventually_three K
  unfold QGCT.Prefix.grid QGCT.Prefix.Fits QGCT.Prefix.Matches at h
  simp only [QGCT.Prefix.sat_language] at h
  exact h

theorem witness_packing :
    P encBits ≠ NP encBits ↔
    ∀ f : List Bool → Bool, ComputableInPolyTime f encBits encBool →
    ∀ a d N : ℕ, ∃ n ≥ N, ∃ r > a*(n+1)^d, ∃ (y : List Bool) (x : Fin r → List Bool),
      y.length = n ∧ (∀ i, (x i).length = n) ∧
      cnfDecoder.decode y ∉ SAT ∧ (∀ i, cnfDecoder.decode (x i) ∈ SAT) ∧
      (∀ i, f (x i) = f y) ∧
      ∀ (i j : Fin r) (w : Fin n → Bool),
        SAT.verifier (cnfDecoder.decode (x i), List.ofFn w) = true →
        SAT.verifier (cnfDecoder.decode (x j), List.ofFn w) = true → i = j := by
  rw [QGCT.Relay.separation_iff]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro hf
  refine forall_congr' fun a => forall_congr' fun d => forall_congr' fun N =>
    exists_congr fun n => and_congr_right fun _ => exists_congr fun r => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨C⟩
    have hh := C.dark
    have hl := C.light
    rw [QGCT.Prefix.sat_language] at hh hl
    exact ⟨C.base,C.sample,C.base_length,C.sample_length,hh,hl,C.same,C.orthogonal⟩
  rintro ⟨y,x,hy,hx,hd,hl,hs,ho⟩
  exact ⟨y,x,hy,hx,by rw [QGCT.Prefix.sat_language]; exact hd,
    by rw [QGCT.Prefix.sat_language]; exact hl,hs,ho⟩

/-- Coordinate numbers in the trusted statement are zero-based. -/
theorem three_swaps (E : ℕ → ℕ → Prop) :
    (∀ f : List Bool → Bool, ComputableInPolyTime f encBits encBool →
     ∃ u v w : List Bool,
       let i := u.length
       let j := i+1+v.length
       let x := u ++ false :: (v ++ true :: w)
       let y := u ++ true :: (v ++ false :: w)
       ((i = 7 ∧ j = 15) ∨ (i = 15 ∧ j = 23) ∨ (i = 7 ∧ j = 23)) ∧
       E i j ∧ cnfDecoder.decode x ∈ SAT ∧ cnfDecoder.decode y ∉ SAT ∧ f x = f y) ↔
    P encBits ≠ NP encBits ∧ E 7 15 ∧ E 15 23 ∧ E 7 23 := by
  rw [← QGCT.Triples.minimal E]
  refine forall_congr' fun f => forall_congr' fun _ => ?_
  simp only [QGCT.Triples.Match,QGCT.Prefix.sat_language,QGCT.Prefix.target]
  constructor
  · rintro ⟨u,v,w,hs,he,h⟩
    refine ⟨_,_,?_,h⟩
    rcases hs with ⟨hp,hq⟩|⟨hp,hq⟩|⟨hp,hq⟩
    · exact .inl ⟨by rw [← hq,← hp]; exact he,u,v,w,hp,hq,rfl,rfl⟩
    · exact .inr (.inl ⟨by rw [← hq,← hp]; exact he,u,v,w,hp,hq,rfl,rfl⟩)
    exact .inr (.inr ⟨by rw [← hq,← hp]; exact he,u,v,w,hp,hq,rfl,rfl⟩)
  rintro ⟨x,y,hs,h⟩
  rcases hs with ⟨he,u,v,w,hp,hq,rfl,rfl⟩|⟨he,u,v,w,hp,hq,rfl,rfl⟩|⟨he,u,v,w,hp,hq,rfl,rfl⟩
  · exact ⟨u,v,w,.inl ⟨hp,hq⟩,by rw [hq,hp]; exact he,h⟩
  · exact ⟨u,v,w,.inr (.inl ⟨hp,hq⟩),by rw [hq,hp]; exact he,h⟩
  exact ⟨u,v,w,.inr (.inr ⟨hp,hq⟩),by rw [hq,hp]; exact he,h⟩

theorem circuit_lower (m : ℕ) (hm : 254 ≤ m) :
    2*m-142 ≤ Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single (fun x : Fin m → Bool => decide (cnfDecoder.decode (List.ofFn x) ∈ SAT))) := by
  have h := QGCT.Consistency.Locks.Window.sat_gates hm
  rw [QGCT.Prefix.sat_language] at h
  exact h

set_option exponentiation.threshold 500 in
theorem extended_catalog (i : ℕ) (hi : i+1 < 2^397) :
    ∃ x : List Bool, x.length ≤ 5862 ∧
      ¬ (pIndexed (i,x) = true ↔ cnfDecoder.decode x ∈ SAT) := by
  exact QGCT.Fourth.finite_catalog hi

theorem fourth_rank (K : Type*) [Field K] :
    ∀ᶠ n : ℕ in atTop, 4 ≤
      (Matrix.of (fun i j : Fin (n+1) =>
        if ∃ a : Fin i.val, ∀ x : List Bool, x.length ≤ j.val →
            (pIndexed (a.val,x) = true ↔ cnfDecoder.decode x ∈ SAT)
        then (1 : K) else 0)).rank := by
  have h := QGCT.Fourth.eventually_four K
  unfold QGCT.Prefix.grid QGCT.Prefix.Fits QGCT.Prefix.Matches at h
  simp only [QGCT.Prefix.sat_language] at h
  exact h

theorem circuit_ratio (m : ℕ) :
    2*m + m/125 - 311 ≤ Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single (fun x : Fin m → Bool => decide (cnfDecoder.decode (List.ofFn x) ∈ SAT))) := by
  have h := QGCT.Consistency.Signals.sat_gates m
  rw [QGCT.Prefix.sat_language] at h
  exact h

theorem circuit_rate (m : ℕ) :
    2*m + m/37 - 72 ≤ Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single (fun x : Fin m → Bool => decide (cnfDecoder.decode (List.ofFn x) ∈ SAT))) := by
  have h := QGCT.Consistency.LocalBits.sat_gates m
  rw [QGCT.Prefix.sat_language] at h
  exact h

open scoped RealInnerProductSpace BigOperators in
theorem walsh_minimum (d r : ℕ) (B : ℝ) (hr : r ≤ 2^(d+d)) (hp : 0 < r) (hb : 0 ≤ B) :
    let X := Fin (d+d) → Bool
    let N := (2:ℝ)^(d+d)
    let θ := min (B*2^d/r) 1
    IsLeast {e : ℝ | ∃ A : Matrix X X ℝ, A.rank ≤ r ∧
      (∃ (S : Type) (_ : Fintype S) (u v : X → EuclideanSpace ℝ S),
        (∀ i j, ⟪u i, v j⟫ = A i j) ∧
        (∀ i, ‖u i‖^2 ≤ B) ∧ (∀ j, ‖v j‖^2 ≤ B)) ∧
      ∑ j, ∑ i, ((if i ⬝ᵥ j then (-1 : ℝ) else 1) - A i j)^2 = e}
      (N^2 - N*r*(2*θ-θ^2)) := by
  have h := QGCT.Walsh.minimum hr hp hb
  simpa only [QGCT.Walsh.possible,QGCT.Walsh.loss,QGCT.Walsh.exactMatrix,
    Matrix.of_apply,QGCT.Walsh.kernel,Bool.false_xor,BitString.signVal,
    QGCT.Walsh.optimum,QGCT.Factorization.Budget] using h

open scoped RealInnerProductSpace in
theorem euclidean_compression {I J S : Type} [Fintype I] [Fintype S]
    (A : Matrix I J ℝ) (u : I → EuclideanSpace ℝ S) (v : J → EuclideanSpace ℝ S)
    (h : ∀ i j, ⟪u i,v j⟫ = A i j) :
    ∃ (x : I → EuclideanSpace ℝ (Fin A.rank)) (y : J → EuclideanSpace ℝ (Fin A.rank)),
    (∀ i j, ⟪x i,y j⟫ = A i j) ∧ (∀ i, ‖x i‖^2 ≤ ‖u i‖^2) ∧ (∀ j, ‖y j‖^2 ≤ ‖v j‖^2) := by
  exact QGCT.Factorization.compress h

open scoped RealInnerProductSpace BigOperators in
theorem real_walsh_frontier (d r : ℕ) (B : ℝ) (hr : r ≤ 2^d) (hp : 0 < r)
    (hb : 0 < B) (hu : B * Real.sqrt (2^d) ≤ r) :
    let X := Fin d → Bool
    let N := (2:ℝ)^d
    let θ := B * Real.sqrt N / r
    ∃ t, IsLeast {e : ℝ | ∃ A : Matrix X X ℝ, A.rank ≤ r ∧
      (∃ (S : Type) (_ : Fintype S) (u v : X → EuclideanSpace ℝ S),
        (∀ i j, ⟪u i,v j⟫ = A i j) ∧
        (∀ i, ‖u i‖^2 ≤ B) ∧ (∀ j, ‖v j‖^2 ≤ B)) ∧
      ∑ j, ∑ i, ((if i ⬝ᵥ j then (-1 : ℝ) else 1) - A i j)^2 = e} t ∧
      (t = N^2 - N*r*(2*θ-θ^2) ↔ Even d ∨ (r ≠ 1 ∧ r+1 ≠ 2^d)) := by
  obtain ⟨t,ht⟩ := QGCT.Frames.attained d r hb.le
  refine ⟨t, ?_, ?_⟩
  · simpa only [QGCT.Walsh.possible,QGCT.Walsh.loss,QGCT.Walsh.exactMatrix,
      Matrix.of_apply,QGCT.Walsh.kernel,Bool.false_xor,BitString.signVal,
      QGCT.Factorization.Budget] using ht
  rw [← QGCT.Frames.criterion hr hp hb hu]
  change t = QGCT.Walsh.optimum d r (B * Real.sqrt (2^d) / r) ↔ _
  exact ⟨fun e => e ▸ ht, fun h => ht.unique h⟩

open scoped InnerProductSpace BigOperators in
theorem complex_walsh_minimum (d r : ℕ) (B : ℝ) (hr : r ≤ 2^d) (hp : 0 < r) (hb : 0 ≤ B) :
    let X := Fin d → Bool
    let N := (2:ℝ)^d
    let θ := min (B * Real.sqrt N / r) 1
    IsLeast {e : ℝ | ∃ A : Matrix X X ℂ, A.rank ≤ r ∧
      (∃ (S : Type) (_ : Fintype S) (u v : X → EuclideanSpace ℂ S),
        (∀ i j, ⟪u i,v j⟫_ℂ = A i j) ∧
        (∀ i, ‖u i‖^2 ≤ B) ∧ (∀ j, ‖v j‖^2 ≤ B)) ∧
      ∑ j, ∑ i, ‖((if i ⬝ᵥ j then (-1 : ℝ) else 1):ℂ) - A i j‖^2 = e}
      (N^2 - N*r*(2*θ-θ^2)) := by
  have h := QGCT.WalshComplex.minimum hr hp hb
  simpa only [QGCT.WalshComplex.errors, QGCT.WalshComplex.distSq,
    QGCT.Walsh.kernel, Bool.false_xor, BitString.signVal,
    QGCT.Walsh.optimum, QGCT.WalshComplex.Budget, apply_ite Complex.ofReal,
    Complex.ofReal_neg, Complex.ofReal_one] using h

open Cslib.Logic.PL in
theorem deletion_bursts :
    P encBits ≠ NP encBits ↔
    let φ := fun x : List Bool => cnfDecoder.decode x
    let leaf := fun x : List Bool => CNF.eval
      (fun v => (φ x).any fun D => D.any fun a => (a.1 == v) && a.2) (φ x)
    let cut := fun x y : List Bool =>
      ∃ l w r : List Bool, w ≠ [] ∧ x = l ++ w ++ r ∧ y = l ++ r
    let split := fun x y z : List Bool => cut x y ∧ cut x z ∧
      ∃ (u v : CNF ℕ) (a b : Literal ℕ) (s : Clause ℕ),
        φ x = u ++ (a :: b :: s) :: v ∧
        φ y = u ++ (b :: s) :: v ∧ φ z = u ++ (a :: s) :: v
    let f := fun i x => pIndexed (i,x) = true
    let bad := fun i x =>
      ((∀ D ∈ φ x, D.length ≤ 1) ∧ ¬(f i x ↔ leaf x = true)) ∨
      ∃ y z, split x y z ∧ ¬(f i x ↔ f i y ∨ f i z)
    let A := fun i c n : ℕ =>
      ((Finset.univ.image fun z : Fin n → Bool => List.ofFn z).filter fun x =>
        ((φ x).length = c ∧ 0 < (φ x).vars.length) ∧ bad i x).card
    ∀ i N : ℕ, ∃ c > N, ∃ p q : ℕ, c ≤ p ∧ p < q ∧
      ∀ d : ℕ, 2^d ≤ A i c (p+4*d) + A i c (q+4*d) := by
  dsimp only
  refine QGCT.Consistency.Duplicate.uniform_iff.trans ?_
  refine forall_congr' fun i => forall_congr' fun N => exists_congr fun c =>
    and_congr_right fun _ => ?_
  unfold QGCT.Consistency.Duplicate.Burst
  refine exists_congr fun p => exists_congr fun q => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun d => ?_
  apply iff_of_eq
  congr 2
  all_goals
    apply congrArg Finset.card
    ext x
    simp only [QGCT.Consistency.Duplicate.layer, Finset.mem_filter]
    rfl

open scoped RealInnerProductSpace BigOperators in
theorem walsh_penalty (d k : ℕ) (B : ℝ) (hd : Odd d) (hl : 3 ≤ d)
    (he : k = 1 ∨ k+1 = 2^d) (hk : 0 < k) (hb : 0 ≤ B) :
    let X := Fin d → Bool
    let N := (2:ℝ)^d
    let θ := min (B * Real.sqrt N / k) 1
    ∀ A : Matrix X X ℝ, A.rank ≤ k →
      (∃ (S : Type) (_ : Fintype S) (u v : X → EuclideanSpace ℝ S),
        (∀ i j, ⟪u i,v j⟫ = A i j) ∧
        (∀ i, ‖u i‖^2 ≤ B) ∧ (∀ j, ‖v j‖^2 ≤ B)) →
      (max 0 (θ * Real.sqrt ((k:ℝ)^2 + 1/N^2) - B * Real.sqrt N))^2 ≤
        (∑ j, ∑ i, ((if i ⬝ᵥ j then (-1 : ℝ) else 1) - A i j)^2) -
          (N^2 - N*k*(2*θ-θ^2)) := by
  intro X N θ A hr h
  have hh := QGCT.WalshGap.quantitative hd hl he hk hb (A:=A) hr h rfl
  simpa only [QGCT.WalshGap.penalty,QGCT.WalshGap.gap,QGCT.Walsh.loss,QGCT.Walsh.exactMatrix,
    Matrix.of_apply,QGCT.Walsh.kernel,Bool.false_xor,BitString.signVal] using hh

theorem support_count (n : ℕ) (hn : 2116 ≤ n) :
    let m := (Finset.univ.image (fun x : Fin n → Bool =>
      (cnfDecoder.decode (List.ofFn x)).vars.toFinset)).card
    (n:ℝ)/8 + (9/184) * Real.sqrt n - 63/2 ≤ Real.logb 2 m ∧
      Real.logb 2 m ≤ (n:ℝ)/8 + (1+2*Real.sqrt (n/8)) / Real.log 2 := by
  exact QGCT.Quantum.SatEntropy.correction hn
    ((QGCT.Quantum.SatEntropy.maximum_le _).trans (QGCT.Quantum.SatEntropy.yes_le _)) le_rfl

open Cslib.Circuits Cslib.Logic.PL in
theorem unit_support_density {L : ℕ} {σ : Signature} (C : Circuit σ L 1) (B : Interpretation σ Bool)
    (hf : C.FanInAtMost 2) (hL : 431 ≤ L) (hs : C.size + 426 ≤ L) :
    let units := fun x : Fin L → Bool =>
      ∃ F : CNF ℕ, List.ofFn x = encCNF F ∧ ∀ c ∈ F, List.length c = 1
    let names := fun x : Fin L → Bool => (cnfDecoder.decode (List.ofFn x)).vars.toFinset
    let bad := Finset.univ.filter fun x : Fin L → Bool =>
      units x ∧ ¬ (C.eval B x 0 = true ↔ cnfDecoder.decode (List.ofFn x) ∈ SAT)
    let width := (bad.powerset.filter fun U =>
      ∀ x ∈ U, ∀ y ∈ U, names x ⊆ names y → x = y).sup Finset.card
    ((Finset.univ.filter units).image names).card ≤ 2^118 * (L+19)^3 * (L+1)^4 * width := by
  intro units names bad width
  have he : bad = QGCT.Quantum.SatRobust.wrong C B := by
    ext x
    simp only [bad,QGCT.Quantum.SatRobust.wrong,Finset.mem_filter,Finset.mem_univ,true_and]
    refine and_congr Iff.rfl (not_congr ?_)
    symm
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, QGCT.Prefix.sat_language]
    rfl
  have hw : width = QGCT.Quantum.SatEntropy.errorWidth C B := by
    unfold width QGCT.Quantum.SatEntropy.errorWidth
    rw [he]
    apply congrArg (fun W : Finset (Finset (Fin L → Bool)) => W.sup Finset.card)
    ext U
    simp only [Finset.mem_filter,QGCT.Quantum.SatEntropy.Independent,
      QGCT.Quantum.SatEntropy.support_eq,Finset.coe_subset]
    rfl
  rw [hw]
  exact QGCT.Quantum.SatEntropy.unit_density hf hL hs B

theorem name_overhead (L : ℕ) (S : Finset ℕ) :
    let cost := ∑ v ∈ S, (8 * v.size + 1)
    S ∈ Finset.univ.image (fun x : Fin L → Bool =>
      (cnfDecoder.decode (List.ofFn x)).vars.toFinset) ↔
      cost ≤ L+1 ∧ (0 ∈ S → cost ≤ L ∧ 2 ≤ L) := by
  exact QGCT.NameGrowth.raw_support

open Cslib.Logic.PL in
theorem support_growth :
    let vars := fun (L : ℕ) (x : Fin L → Bool) =>
      (cnfDecoder.decode (List.ofFn x)).vars.toFinset
    let total := fun L => (Finset.univ.image (vars L)).card
    let units := fun L => ((Finset.univ.filter fun x : Fin L → Bool =>
      ∃ F : CNF ℕ, List.ofFn x = encCNF F ∧ ∀ d ∈ F, List.length d = 1).image (vars L)).card
    let a := fun c : ℕ => 2 * (Real.exp (-(c:ℝ) * Real.log 2 / 16) / 4) / Real.log 2
    Tendsto (fun L : ℕ => (Real.logb 2 (total L) - L/8) / Real.sqrt L) atTop (nhds (a 1)) ∧
    Tendsto (fun L : ℕ => (Real.logb 2 (units L) - L/8) / Real.sqrt L) atTop (nhds (a 11)) ∧
    a 11 < a 1 := by
  exact ⟨QGCT.NameGrowth.raw_sharp.limit,QGCT.NameGrowth.unit_sharp.limit,
    QGCT.NameGrowth.strict_correction (show 1 < 11 by decide)⟩

open Cslib.Circuits Cslib.Logic.PL in
theorem error_growth {σ : ℕ → Signature} (C : ∀ L : ℕ, Circuit (σ L) L 1)
    (B : ∀ L, Interpretation (σ L) Bool)
    (h : ∀ᶠ L in atTop, (C L).FanInAtMost 2 ∧ (C L).size + 426 ≤ L) :
    let units := fun (L : ℕ) (x : Fin L → Bool) =>
      ∃ F : CNF ℕ, List.ofFn x = encCNF F ∧ ∀ d ∈ F, List.length d = 1
    let vars := fun (L : ℕ) (x : Fin L → Bool) =>
      (cnfDecoder.decode (List.ofFn x)).vars.toFinset
    let bad := fun L => Finset.univ.filter fun x : Fin L → Bool =>
      units L x ∧ ¬ ((C L).eval (B L) x 0 = true ↔ cnfDecoder.decode (List.ofFn x) ∈ SAT)
    let width := fun L => ((bad L).powerset.filter fun U =>
      ∀ x ∈ U, ∀ y ∈ U, vars L x ⊆ vars L y → x = y).sup Finset.card
    Tendsto (fun L : ℕ => (Real.logb 2 (width L) - L/8) / Real.sqrt L)
      atTop (nhds (2 * (Real.exp (-(11:ℝ) * Real.log 2 / 16) / 4) / Real.log 2)) := by
  intro units vars bad width
  have hw : width = fun L => QGCT.Quantum.SatEntropy.errorWidth (C L) (B L) := by
    funext L
    have he : bad L = QGCT.Quantum.SatRobust.wrong (C L) (B L) := by
      ext x
      simp only [bad,QGCT.Quantum.SatRobust.wrong,Finset.mem_filter,Finset.mem_univ,true_and]
      refine and_congr Iff.rfl (not_congr ?_)
      symm
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, QGCT.Prefix.sat_language]
      rfl
    unfold width QGCT.Quantum.SatEntropy.errorWidth
    rw [he]
    apply congrArg (fun W : Finset (Finset (Fin L → Bool)) => W.sup Finset.card)
    ext U
    simp only [Finset.mem_filter,QGCT.Quantum.SatEntropy.Independent,
      QGCT.Quantum.SatEntropy.support_eq,Finset.coe_subset]
    rfl
  rw [hw]
  have hl := (QGCT.NameGrowth.errors_sharp C B h).1.limit
  simpa only [QGCT.NameGrowth.correction,QGCT.NameGrowth.scale,Nat.cast_ofNat] using hl

open Cslib.Circuits Cslib.Logic.PL in
theorem error_profile {σ : ℕ → Signature} (C : ∀ L : ℕ, Circuit (σ L) L 1)
    (B : ∀ L, Interpretation (σ L) Bool)
    (h : ∀ᶠ L in atTop, (C L).FanInAtMost 2 ∧ (C L).size + 426 ≤ L) :
    let bad := fun L => Finset.univ.filter fun x : Fin L → Bool =>
      (∃ F : CNF ℕ, List.ofFn x = encCNF F ∧ ∀ d ∈ F, List.length d = 1) ∧
      ¬ ((C L).eval (B L) x 0 = true ↔ cnfDecoder.decode (List.ofFn x) ∈ SAT)
    let errors := fun L => (bad L).image (fun x =>
      (cnfDecoder.decode (List.ofFn x)).vars.toFinset)
    let a := Real.exp (-((11:ℕ):ℝ) * Real.log 2 / 16) / 4
    let gap := fun (L : ℕ) (x : ℝ) (S : Finset ℕ) =>
      |((S.filter fun v => ⌊x * Real.sqrt L⌋₊ < v.size).card : ℝ) / Real.sqrt L -
        a * Real.exp (-(8 * a) * x)|
    ∀ x : ℝ, 0 ≤ x → ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ L in atTop,
      (((errors L).filter fun S => δ ≤ gap L x S).card:ℝ) ≤
        (errors L).card * Real.exp (-η * Real.sqrt L) := by
  intro bad errors a gap
  have he : errors = QGCT.NameGrowth.mistakes C B := by
    funext L
    have hh : bad L = QGCT.Quantum.SatRobust.wrong (C L) (B L) := by
      ext x
      simp only [bad,QGCT.Quantum.SatRobust.wrong,Finset.mem_filter,Finset.mem_univ,true_and]
      refine and_congr Iff.rfl (not_congr ?_)
      symm
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, QGCT.Prefix.sat_language]
      rfl
    unfold errors QGCT.NameGrowth.mistakes
    rw [hh]
    rfl
  rw [he]
  exact QGCT.NameGrowth.errors_typical C B h

open scoped ComplexOrder in
theorem parity_price (F : Finset (Finset ℕ)) (b : ℝ) (hp : 0 ≤ b) (hb : b ≤ 1) :
    let expenses := fun F : Finset (Finset ℕ) =>
      let J := ↥(F.biUnion id) → Bool
      let z := fun (q : J) (S : ↥F) => ∏ i : ↥(F.biUnion id),
        if i.val ∈ S.val ∧ q i = true then (-1:ℝ) else 1
      {n : ℕ | ∃ (A : Type) (_ : Fintype A) (label : ↥F → A) (D : A → Type)
          (_ : ∀ k, Fintype (D k)) (_ : ∀ k, DecidableEq (D k))
          (ρ : ∀ i, Matrix (D (label i)) (D (label i)) ℂ)
          (P : J → ∀ k, Matrix (D k) (D k) ℂ),
        (∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1) ∧
        (∀ j k, (P j k).PosSemidef ∧ (1 - P j k).PosSemidef) ∧
        b * Fintype.card (↥F) * Fintype.card J ≤
          ∑ j, ∑ i, z j i * (2 * (ρ i * P j (label i)).trace.re - 1) ∧
        n = ∑ k, Fintype.card (D k)}
    IsLeast (expenses F) (sInf (expenses F)) ∧
      b^2 * F.card ≤ ((sInf (expenses F) : ℕ) : ℝ) ∧ sInf (expenses F) ≤ F.card := by
  exact ⟨QGCT.NameGrowth.price_spec F hb,QGCT.NameGrowth.price_bounds F hp hb⟩

open scoped ComplexOrder in
open Cslib.Circuits Cslib.Logic.PL in
theorem typical_boundary {σ : ℕ → Signature} (C : ∀ L : ℕ, Circuit (σ L) L 1)
    (B : ∀ L, Interpretation (σ L) Bool)
    (h : ∀ᶠ L in atTop, (C L).FanInAtMost 2 ∧ (C L).size + 426 ≤ L)
    (X : Finset ℝ) (hx : ∀ x ∈ X, 0 ≤ x) (δ b : ℝ)
    (hd : 0 < δ) (hp : 0 < b) (hb : b ≤ 1) :
    let bad := fun L => Finset.univ.filter fun x : Fin L → Bool =>
      (∃ F : CNF ℕ, List.ofFn x = encCNF F ∧ ∀ d ∈ F, List.length d = 1) ∧
      ¬ ((C L).eval (B L) x 0 = true ↔ cnfDecoder.decode (List.ofFn x) ∈ SAT)
    let errors := fun L => (bad L).image (fun x =>
      (cnfDecoder.decode (List.ofFn x)).vars.toFinset)
    let a := Real.exp (-((11:ℕ):ℝ) * Real.log 2 / 16) / 4
    let gap := fun (L : ℕ) (x : ℝ) (S : Finset ℕ) =>
      |((S.filter fun v => ⌊x * Real.sqrt L⌋₊ < v.size).card : ℝ) / Real.sqrt L -
        a * Real.exp (-(8 * a) * x)|
    let typical := fun L => (errors L).filter fun S => ∀ x ∈ X, gap L x S < δ
    let expenses := fun F : Finset (Finset ℕ) =>
      let J := ↥(F.biUnion id) → Bool
      let z := fun (q : J) (S : ↥F) => ∏ i : ↥(F.biUnion id),
        if i.val ∈ S.val ∧ q i = true then (-1:ℝ) else 1
      {n : ℕ | ∃ (A : Type) (_ : Fintype A) (label : ↥F → A) (D : A → Type)
          (_ : ∀ k, Fintype (D k)) (_ : ∀ k, DecidableEq (D k))
          (ρ : ∀ i, Matrix (D (label i)) (D (label i)) ℂ)
          (P : J → ∀ k, Matrix (D k) (D k) ℂ),
        (∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1) ∧
        (∀ j k, (P j k).PosSemidef ∧ (1 - P j k).PosSemidef) ∧
        b * Fintype.card (↥F) * Fintype.card J ≤
          ∑ j, ∑ i, z j i * (2 * (ρ i * P j (label i)).trace.re - 1) ∧
        n = ∑ k, Fintype.card (D k)}
    Tendsto (fun L : ℕ => (Real.logb 2 (sInf (expenses (typical L)) : ℕ) - L/8) / Real.sqrt L)
      atTop (nhds (2 * a / Real.log 2)) := by
  intro bad errors a gap
  have he : errors = QGCT.NameGrowth.mistakes C B := by
    funext L
    have hh : bad L = QGCT.Quantum.SatRobust.wrong (C L) (B L) := by
      ext x
      simp only [bad,QGCT.Quantum.SatRobust.wrong,Finset.mem_filter,Finset.mem_univ,true_and]
      refine and_congr Iff.rfl (not_congr ?_)
      symm
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, QGCT.Prefix.sat_language]
      rfl
    unfold errors QGCT.NameGrowth.mistakes
    rw [hh]
    rfl
  rw [he]
  exact (QGCT.NameGrowth.error_price C B h X hx hd hp hb).limit

end YonedaAI
