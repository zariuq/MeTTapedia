module

public import ProbabilityTheory.Cox
public import Mettapedia.ProbabilityTheory.Cox.Regraduation

/-!
# Cox probability foundations

The proof implementation and declarations live in `ProbabilityTheory.Cox` in the
standalone foundations package. Product regraduation applies on `(0,1]` under
its stated range, order, associativity and continuity hypotheses. Complement
calibration requires additional compatibility; product normalization alone does
not select the scale. Local controls examine which hypotheses they omit.
-/
