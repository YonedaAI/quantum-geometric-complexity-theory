module

public import QGCT.Consistency.RowMasks

/-!
# Complete certificates for distances zero through fifteen

Each pair gives an offset and the exact binary word. The
kernel checks the decoder on the original word and the two
changes, as well as coverage under every compatible pattern of
prescribed bits in the full local window.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.LocalBits

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}

theorem gap0 (e : Bool) : Ready 0 e := by
  cases e
  · exact Covered.ready (xs := [
    (2,"100100"),(4,"1110011100"),(7,"111011100100"),
    (8,"100111010110")]) (by decide)
  · exact Covered.ready (xs := [
    (0,"100"),(2,"1111100")]) (by decide)

theorem gap1 (e : Bool) : Ready 1 e := by
  cases e
  · exact Covered.ready (xs := [
    (2,"10000100"),(4,"11110010110"),(5,"111011110110"),
    (4,"1010000100")]) (by decide)
  · exact Covered.ready (xs := [
    (2,"100100"),(4,"1110011100"),(4,"100101011110"),
    (0,"101011110100")]) (by decide)

theorem gap2 (e : Bool) : Ready 2 e := by
  cases e
  · exact Covered.ready (xs := [
    (0,"10100"),(2,"111111100"),(6,"1110110101011110")]) (by decide)
  · exact Covered.ready (xs := [
    (0,"100100"),(2,"111100110"),(2,"100111011110")]) (by decide)

theorem gap3 (e : Bool) : Ready 3 e := by
  cases e
  · exact Covered.ready (xs := [
    (0,"100100"),(6,"1110111111110100"),(2,"1001100100"),
    (0,"10011100")]) (by decide)
  · exact Covered.ready (xs := [
    (2,"10011100"),(4,"11111100110100"),(2,"111010110100"),
    (8,"10011101011100"),(4,"1010011100")]) (by decide)

theorem gap4 (e : Bool) : Ready 4 e := by
  cases e
  · exact Covered.ready (xs := [
    (0,"1010100"),(1,"111011110100"),(2,"11011001010110")]) (by decide)
  · exact Covered.ready (xs := [
    (0,"10100100"),(2,"11010010110"),(4,"10101011011100")]) (by decide)

theorem gap5 (e : Bool) : Ready 5 e := by
  cases e
  · exact Covered.ready (xs := [
    (0,"10010100"),(2,"111110011100"),(4,"1011011110010110100"),
    (2,"1010010100")]) (by decide)
  · exact Covered.ready (xs := [
    (0,"100100100"),(3,"11011101011100"),(2,"111011100110"),
    (2,"1001111100")]) (by decide)

theorem gap6 (e : Bool) : Ready 6 e := by
  cases e
  · exact Covered.ready (xs := [
    (0,"100100100"),(0,"11101110100"),(2,"110100100100"),
    (1,"1110111111100100")]) (by decide)
  · exact Covered.ready (xs := [
    (0,"1010100100"),(2,"11011101111100"),(4,"1011010011100"),
    (5,"11101011110100"),(4,"10100111011110")]) (by decide)

theorem gap7 (e : Bool) : Ready 7 e := by
  cases e
  · exact Covered.ready (xs := [
    (0,"1001010100"),(0,"111010011100"),(2,"111001011100"),
    (2,"1001111110010110")]) (by decide)
  · exact Covered.ready (xs := [
    (0,"10010100100"),(5,"11101011010010110"),(1,"10101111100110"),
    (2,"11010010010110100"),(4,"1010010011011100")]) (by decide)

theorem gap8 (e : Bool) : Ready 8 e := by
  cases e
  · exact Covered.ready (xs := [
    (0,"10010010100"),(0,"1110111110100"),(2,"11110111011110"),
    (1,"11101111111010010100"),(9,"1001110110111011100110")]) (by decide)
  · exact Covered.ready (xs := [
    (1,"101011110100"),(0,"101010110100"),(4,"11100111010010110110"),
    (2,"110111011110"),(0,"100111010110"),(1,"10101111011100")]) (by decide)

theorem gap9 (e : Bool) : Ready 9 e := by
  cases e
  · exact Covered.ready (xs := [
    (0,"100100100100"),(0,"11101101111100"),(2,"11111001010100"),
    (2,"110100111010110")]) (by decide)
  · exact Covered.ready (xs := [
    (0,"1001010110100"),(4,"1011010010100100"),(0,"101001110011100"),
    (2,"110110111011110"),(2,"10010010011100"),(1,"1010111111100110")]) (by decide)

theorem gap10 (e : Bool) : Ready 10 e := by
  cases e
  · exact Covered.ready (xs := [
    (0,"1001001011100"),(0,"1110110100100"),(2,"1111011101111110"),
    (0,"100111011011100"),(2,"111001001110100"),(2,"1001001010110100")]) (by decide)
  · exact Covered.ready (xs := [
    (0,"100111011100"),(2,"100111001010100"),(2,"1111100111010110"),
    (0,"10100100100100"),(1,"10101111100100110"),(1,"10101111010100")]) (by decide)

theorem gap11 (e : Bool) : Ready 11 e := by
  cases e
  · exact Covered.ready (xs := [
    (0,"11101101011100"),(2,"111010111010011100"),(0,"110111101001010110"),
    (2,"1110010111111100"),(0,"1001101111011100"),(2,"110100111011100")]) (by decide)
  · exact Covered.ready (xs := [
    (2,"110110111011110"),(0,"100100110100100"),(0,"1111010110101011110"),
    (3,"11010011101110011100"),(1,"10101111010011100"),(4,"111001001101111100"),
    (2,"1101001001111100"),(1,"10101111011010110")]) (by decide)

theorem gap12 (e : Bool) : Ready 12 e := by
  cases e
  · exact Covered.ready (xs := [
    (0,"100100111111100"),(2,"1110101101001011100"),(0,"111010100100100"),
    (1,"11101111111011110100"),(0,"10010110101111100"),(2,"11100110101110100"),
    (1,"10101111110100100")]) (by decide)
  · exact Covered.ready (xs := [
    (0,"11100111011100"),(0,"1011101010100100"),(5,"11010010011011100100"),
    (2,"11101110011011011100"),(1,"101011111110010100"),(2,"111111100111010110"),
    (7,"1110111001101011011100110")]) (by decide)

theorem gap13 (e : Bool) : Ready 13 e := by
  cases e
  · exact Covered.ready (xs := [
    (0,"1001001101110100"),(0,"1101110010011100"),(2,"10111001011010011100"),
    (2,"111010101011011100"),(4,"111110011110111001110010110"),(1,"101011110111010110")]) (by decide)
  · exact Covered.ready (xs := [
    (0,"110110111011100"),(2,"1110100101011100100"),(0,"1011011011010011100"),
    (1,"10101111110100100"),(2,"1001001110111001111110110"),(4,"101101110011010111011110"),
    (7,"11101110010011111110100"),(3,"110100111110110101011110"),(4,"1111010010100111110110")]) (by decide)

theorem gap14 (e : Bool) : Ready 14 e := by
  cases e
  · exact Covered.ready (xs := [
    (0,"10010010101010100"),(0,"11101101010110100"),(5,"11011011100110111010110100"),
    (2,"111010111010101111100110"),(3,"1001001001001110011100110"),(2,"1110011110110100100"),
    (0,"10010010111111100"),(2,"1010011110101010100")]) (by decide)
  · exact Covered.ready (xs := [
    (0,"1010110111011100"),(2,"110111001010101110110"),(0,"110101010011100100"),
    (2,"1101001011110100100"),(0,"101111101110100100"),(0,"111110100111010110"),
    (5,"11011010011011111101110100")]) (by decide)

theorem gap15 (e : Bool) : Ready 15 e := by
  cases e
  · exact Covered.ready (xs := [
    (1,"101011110111011100"),(0,"101101010101011100"),(0,"11101011101101011100"),
    (0,"10010010010010011110110"),(2,"100100100111010100100"),(2,"1111101110111110010110"),
    (4,"101010110100101010010100"),(5,"100110100111111100100100")]) (by decide)
  · exact Covered.ready (xs := [
    (0,"11110110111011100"),(2,"1101001101001101010110"),(0,"1011100101011110100"),
    (0,"11100111111100101011110"),(2,"11100111111011101011100"),(0,"111110111001110011100"),
    (5,"11011010011111110110100"),(2,"1101001111110111011100"),(0,"1011101010110100100"),
    (2,"1010011110111011100")]) (by decide)


theorem ready (hd : d ≤ 15) (e : Bool) : Ready d e := by
  have hh : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gap0 e
  · exact gap1 e
  · exact gap2 e
  · exact gap3 e
  · exact gap4 e
  · exact gap5 e
  · exact gap6 e
  · exact gap7 e
  · exact gap8 e
  · exact gap9 e
  · exact gap10 e
  · exact gap11 e
  · exact gap12 e
  · exact gap13 e
  · exact gap14 e
  · exact gap15 e

end QGCT.Consistency.LocalBits
