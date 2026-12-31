import QGCT.Blocks.Finite
import QGCT.Control.Inverse

/-!
Exact scalar amplitudes and word dimensions. These two finite
records illustrate the formulas. They are not claims about a
particular Hamiltonicity instance.
-/

open QGCT.Torsion QGCT.Blocks

def levels : List ℕ := [0, 1, 0, 2, 3, 1]
def flat : List ℕ := [0, 0, 0, 0]

#eval (List.range 5).map (compute levels)
#eval (List.range 5).map (compute flat)
#eval (List.range 13).map (report levels)
#eval (List.range 13).map (report flat)
#eval (List.range 13).map (report [])

#eval (List.range 7).map QGCT.Control.factor
#eval (List.range 5).map (QGCT.Control.cutoff 2)
