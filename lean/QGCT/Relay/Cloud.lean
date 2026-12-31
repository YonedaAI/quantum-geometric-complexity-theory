module

public import QGCT.Relay.Growth
public import QGCT.Sight.Queries

/-!
# A label class containing mutually orthogonal positive verifier states and a dark baseline
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Relay

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Quantum
open QGCT.Deletion
variable {n : ℕ}

variable {f : Word → Bool} {r : ℕ}

theorem row_iff {x : Word} (hx : x.length = n) :
    x ∈ sat.language ↔ ∃ w, row n x w = true := by
  rw [Description.accepts,sat_length,Polynomial.eval_X,hx]
  constructor
  · rintro ⟨w,rfl,hw⟩
    exact ⟨w.get,by simpa only [row,List.ofFn_get] using hw⟩
  rintro ⟨w,h⟩
  exact ⟨List.ofFn w,List.length_ofFn,h⟩

structure Cloud (f : Word → Bool) (n r : ℕ) where
  base : Word
  sample : Fin r → Word
  base_length : base.length = n
  sample_length : ∀ i, (sample i).length = n
  dark : base ∉ sat.language
  light : ∀ i, sample i ∈ sat.language
  same : ∀ i, f (sample i) = f base
  orthogonal : ∀ i j w, row n (sample i) w = true → row n (sample j) w = true → i = j

theorem Cloud.off (C : Cloud f n r) (w : BitString n) : row n C.base w = false :=
  Bool.eq_false_iff.mpr fun h => C.dark ((row_iff C.base_length).mpr ⟨w,h⟩)

theorem Cloud.on (C : Cloud f n r) (i : Fin r) :
    ∃ w, row n (C.sample i) w = true :=
  (row_iff (C.sample_length i)).mp (C.light i)

theorem cloud_of_mixed {m q : ℕ} (h : Mixed f m q) (hk : 2*q+1 < 2^m) :
    ∃ r > q, Nonempty (Cloud f (width m) r) := by
  obtain ⟨x,y,S,hx,hy,hp,hn,hs,hr⟩ := h
  let e := (Fintype.equivFin (↥S)).symm
  have he (i : Fin (Fintype.card (↥S))) : (e i).val < 2^x.length := by
    rw [hx]
    exact ((hr _ (e i).property).1).trans hk
  refine ⟨_,by simpa only [Fintype.card_coe] using hs,⟨y,fun i => tag x (e i).val,
    hy,fun i => by rw [tag_length,hx],hn,fun i => (tag_sat ..).mpr hp,
    fun i => (hr _ (e i).property).2,?_⟩⟩
  intro i j w hi hj
  exact e.injective (Subtype.ext (tag_disjoint (he i) (he j) hi hj))

theorem clouds (h : YonedaAI.UniformGoal)
    (hf : ComputableInPolyTime f encBits encBool) (a d N : ℕ) :
    ∃ n ≥ N, ∃ r > a*(n+1)^d, Nonempty (Cloud f n r) := by
  obtain ⟨m,hm,ht,hh⟩ := abundant h hf a d N
  exact ⟨width m,hm.trans (bound m).1,cloud_of_mixed hh ht⟩
end QGCT.Relay
