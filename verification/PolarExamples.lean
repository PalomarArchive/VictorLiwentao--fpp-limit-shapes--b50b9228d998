module

public meta import ProofAtlas.FPP.PolarEval

/-!
# Level-one checks of the rational polar distance in §4.3

At n = 1 both rows consist of the origin. The polar of the unit square
has maximum one-norm 1. The polar of the unit diamond has maximum
one-norm 2. Both comparisons use the complete row generator.
-/

open ProofAtlas.FPP.Lattice.PolyEval

#guard distanceRat {(-1,-1), (-1,1), (1,-1), (1,1)} 1 0 == 1
#guard distanceRat {(-1,0), (1,0), (0,-1), (0,1)} 1 0 == 2
