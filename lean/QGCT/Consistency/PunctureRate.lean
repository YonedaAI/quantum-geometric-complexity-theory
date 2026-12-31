module

public import QGCT.Consistency.Puncture

/-!
# Sharp quarter exponent for the one-clause control

The nested framing permits one free bit in each four raw bits, with
one additional linear choice for the split between two literal fields.
The upper bound allows all truncated words and noncanonical payloads.
The lower bound uses the independent sign fields of two literal copies.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Puncture

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization

variable {r s t u v w : Word} {a : Term} {i c N : ℕ}

open Duplicate


def stop (i : Fin 3) : Word := if i = 0 then [] else [decide (i = 1)]

theorem ending (hu : undelimit x = []) (hd : dropDelimited x = []) :
    ∃ i, x = stop i := by
  cases x with
  | nil => exact ⟨0,rfl⟩
  | cons b x =>
    cases b with
    | false =>
      change x = [] at hd
      exact ⟨2,by rw [hd]; rfl⟩
    | true =>
      cases x with
      | nil => exact ⟨1,rfl⟩
      | cons b x => simp at hu

theorem final_field (h : frames x = [u]) : ∃ i, x = First.tag u ++ stop i := by
  obtain ⟨_,he,ht⟩ := unframe h
  have hn : dropDelimited x = [] := by
    by_contra hh
    rw [frames_of_ne_nil hh] at ht
    contradiction
  obtain ⟨s,hs,hu,hd⟩ := tail_form x
  obtain ⟨i,hi⟩ := ending hu (hd.trans hn)
  exact ⟨i,by rw [← hi,← he]; exact hs⟩

theorem pair_fields (h : frames x = [u,v]) :
    ∃ i, x = delimit u ++ First.tag v ++ stop i := by
  obtain ⟨_,he,ht⟩ := unframe h
  have hn : dropDelimited x ≠ [] := by
    intro hh
    simp [hh] at ht
  obtain ⟨i,hi⟩ := final_field ht
  exact ⟨i,by rw [List.append_assoc,← hi,← he]; exact full hn⟩

def shell (a b : Fin 3) (e : Bool) (u v : Word) : Word :=
  First.tag ((if e then delimit u else []) ++ First.tag v ++ stop a) ++ stop b

theorem shape (h : formula x = point ∨ formula x = double) :
    ∃ a b e u v, (e = false → u = []) ∧ x = shell a b e u v := by
  have hh := active_of_type h
  have hc := hh.1
  rw [clauses,parse,List.length_map,List.length_eq_one_iff] at hc
  obtain ⟨y,hy⟩ := hc
  obtain ⟨b,hb⟩ := final_field hy
  have hs : (frames y).length = 1 ∨ (frames y).length = 2 := by
    have he : slots x = 1 ∨ slots x = 2 := by
      rcases h with he|he
      · exact Or.inl (by rw [slots,he]; rfl)
      exact Or.inr (by rw [slots,he]; rfl)
    simpa [slots,parse,hy,CNF.length_vars,clause] using he
  rcases hs with hs|hs
  · obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp hs
    obtain ⟨a,ha⟩ := final_field hv
    exact ⟨a,b,false,[],v,fun _ => rfl,by rw [hb,ha]; rfl⟩
  have hp (s : List Word) (hh : s.length = 2) : ∃ u v, s = [u,v] := by
    cases s with
    | nil => simp at hh
    | cons u s =>
      obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp (Nat.succ.inj hh)
      exact ⟨u,v,by rw [hv]⟩
  obtain ⟨u,v,he⟩ := hp _ hs
  obtain ⟨a,ha⟩ := pair_fields he
  exact ⟨a,b,true,u,v,by simp,by rw [hb,ha]; rfl⟩

def extra (a b : Fin 3) (e : Bool) :=
  (if e then 2 else 0) + 2*(stop a).length + (stop b).length

theorem shell_size (a b : Fin 3) (e : Bool) (u v : Word) (he : e = false → u = []) :
    (shell a b e u v).length = 4*(u++v).length + extra a b e := by
  cases e with
  | false => simp [shell,tag_size,extra,he rfl]; omega
  | true => simp [shell,tag_size,extra]; omega

abbrev Sketch (n : ℕ) := Fin 3 × Fin 3 × Bool × Fin (n/4+1) × BitString (n/4)

def render (n : ℕ) (r : Sketch n) : Word :=
  let (a,b,e,i,t) := r
  let z := (List.ofFn t).take ((n - extra a b e)/4)
  shell a b e (z.take i.val) (z.drop i.val)

theorem words (h : formula x = point ∨ formula x = double) (hn : x.length = n) :
    ∃ r, render n r = x := by
  obtain ⟨a,b,e,u,v,he,rfl⟩ := shape h
  rw [shell_size a b e u v he] at hn
  have hv : (n - extra a b e)/4 = (u++v).length := by omega
  have hu : u.length ≤ n/4 := by rw [List.length_append] at hn; omega
  let z := (u++v) ++ List.replicate (n/4-(u++v).length) false
  have hz : z.length = n/4 := by unfold z; rw [List.length_append,List.length_replicate]; omega
  have ht : ∃ t : BitString (n/4), List.ofFn t = z := by
    have hh (m : ℕ) (hm : z.length = m) : ∃ t : BitString m, List.ofFn t = z := by
      subst m
      exact ⟨z.get,List.ofFn_get _⟩
    exact hh _ hz
  obtain ⟨t,ht⟩ := ht
  refine ⟨(a,b,e,⟨u.length,Nat.lt_succ_of_le hu⟩,t),?_⟩
  simp only [render,hv,ht,z,List.take_left,List.drop_left]

theorem upper (H : OneHole F) (n : ℕ) :
    (layer F 1 n).card ≤ 18*(n/4+1)*2^(n/4) := by
  have hc : (univ : Finset (Sketch n)).card = 18*(n/4+1)*2^(n/4) := by
    simp [Sketch,BitString]; ring
  rw [← hc]
  apply card_le_card_of_surjOn (render n)
  intro x hx
  obtain ⟨hn,ha,hh⟩ := mem_layer.mp hx
  obtain ⟨r,hr⟩ := words ((H.exact ha).mp hh) hn
  exact ⟨r,mem_univ _,hr⟩

def frame (i : Bool) (x : Word) : Word := First.tag x ++ (if i then [false] else [])

theorem frame_read (i : Bool) (h : x ≠ []) : frames (frame i x) = [x] := by
  unfold frame
  rw [frames_of_ne_nil (by simp [tag_ne h]),(tag_suffix _ _).1,(tag_suffix _ _).2]
  cases i <;> simp

theorem frame_size (i : Bool) (x : Word) :
    (frame i x).length = 2*x.length + i.toNat := by
  cases i <;> simp [frame,tag_size]

def payload (u : Word) := field (0,true) u

def pack (i j : Bool) (u v : Word) : Word :=
  frame j (delimit (payload u) ++ frame i (payload v))

theorem gathered (i j : Bool) (u v : Word) :
    (frames (pack i j u v)).map frames = [[payload u,payload v]] := by
  have hp : payload v ≠ [] := List.cons_ne_nil _ _
  rw [pack,frame_read j (by simp),List.map_singleton,frames_delimit_append,frame_read i hp]

theorem packed_type (i j : Bool) (u v : Word) : formula (pack i j u v) = double := by
  have h := congrArg (List.map (List.map lit)) (gathered i j u v)
  simp only [List.map_map,List.map_cons,List.map_nil,payload,field_decodes] at h
  exact h

theorem packed_size (i j : Bool) (u v : Word) :
    (pack i j u v).length = 18+2*i.toNat+j.toNat+4*(u++v).length := by
  have hp (x : Word) : (payload x).length = 2+x.length := by
    change (false::true::x).length = _
    simp; omega
  rw [pack,frame_size,List.length_append,length_delimit,frame_size,hp,hp,List.length_append]
  omega

theorem unpack {i j : Bool} (he : pack i j x y = pack i j u v) : x = u ∧ y = v := by
  have hh := gathered i j x y
  rw [he,gathered] at hh
  have he' (a b : Word) (h : payload a = payload b) : a = b := by
    change false::true::a = false::true::b at h
    exact (List.cons.inj (List.cons.inj h).2).2
  have ht := (List.cons.inj hh).1
  exact ⟨(he' _ _ (List.cons.inj ht).1).symm,(he' _ _ (List.cons.inj (List.cons.inj ht).2).1).symm⟩

def vary (i j : Bool) (d : ℕ) (z : Fin (d+1) × BitString d) :=
  pack i j ((List.ofFn z.2).take z.1.val) ((List.ofFn z.2).drop z.1.val)

theorem vary_inj (i j : Bool) (d : ℕ) : Function.Injective (vary i j d) := by
  rintro ⟨k,s⟩ ⟨l,t⟩ h
  obtain ⟨he,hf⟩ := unpack h
  have hh := congrArg List.length he
  simp only [List.length_take,List.length_ofFn,min_eq_left (Nat.le_of_lt_succ k.isLt),
    min_eq_left (Nat.le_of_lt_succ l.isLt)] at hh
  refine Prod.ext (Fin.ext hh) (List.ofFn_injective ?_)
  exact (List.take_append_drop k.val (List.ofFn s)).symm.trans
    ((congrArg₂ List.append he hf).trans (List.take_append_drop _ _))

theorem lower_split (H : OneHole F) (i j : Bool) (d : ℕ) :
    (d+1)*2^d ≤ (layer F 1 (18+2*i.toNat+j.toNat+4*d)).card := by
  have hc : (univ : Finset (Fin (d+1) × BitString d)).card = (d+1)*2^d := by simp [BitString]
  rw [← hc]
  apply card_le_card_of_injOn (vary i j d)
  · intro z _
    have hs := packed_type i j ((List.ofFn z.2).take z.1.val) ((List.ofFn z.2).drop z.1.val)
    have ha := active_of_type (.inr hs)
    refine mem_layer.mpr ⟨?_,ha,(H.exact ha).mpr (.inr hs)⟩
    rw [vary,packed_size,List.take_append_drop,List.length_ofFn]
  exact (vary_inj i j d).injOn

theorem sharp (H : OneHole F) (hn : 18 ≤ n) :
    (n/4+1)*2^(n/4) ≤ 192*(layer F 1 n).card ∧
      (layer F 1 n).card ≤ 18*(n/4+1)*2^(n/4) := by
  refine ⟨?_,upper H n⟩
  let d := (n-18)/4
  let i := decide (2 ≤ (n-18)%4)
  let j := decide ((n-18)%2 = 1)
  have hi : 18+2*i.toNat+j.toNat+4*d = n := by
    unfold i j d
    by_cases hi : 2 ≤ (n-18)%4 <;> by_cases hj : (n-18)%2 = 1 <;>
      simp [hi,hj] <;> omega
  have hh := lower_split H i j d
  rw [hi] at hh
  have hd : n/4 ≤ d+5 := by unfold d; omega
  have he : n/4+1 ≤ 6*(d+1) := by omega
  have hp : 2^(n/4) ≤ 2^(d+5) := Nat.pow_le_pow_right (by decide) hd
  apply (Nat.mul_le_mul he hp).trans
  rw [pow_add]
  exact (show 6*(d+1)*(2^d*2^5) = 192*((d+1)*2^d) by ring).trans_le
    (Nat.mul_le_mul_left _ hh)

end QGCT.Consistency.Puncture
