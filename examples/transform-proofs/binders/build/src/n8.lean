example (A : Type) (B : A → Type) (C : (w : A) → B w → Type) (x y : A) (hh : x = y) (u : (v : B x) → C x v) : (v : B y) → C y v := Eq.rec (motive := fun w _ => (v : B w) → C x v) u hh
