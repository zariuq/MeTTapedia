inductive ZView where
  | lit : Nat → ZView
  | var : Nat → ZView
  | bump : ZView → ZView
  | add : ZView → ZView → ZView
def zvIndex : Nat → List Nat → Nat
  | _, [] => 0
  | 0, x :: _ => x
  | i+1, _ :: xs => zvIndex i xs
def zvValue (v : List Nat) : ZView → Nat
  | .lit n => n
  | .var i => zvIndex i v
  | .bump e => (zvValue v e).succ
  | .add a b => plusL (zvValue v a) (zvValue v b)
def zvNorm : ZView → ZView
  | .lit n => .lit n
  | .var i => .var i
  | .bump e => .add (zvNorm e) (.lit 1)
  | .add a b => .add (zvNorm a) (zvNorm b)
private theorem plusLone (x : Nat) : plusL x 1 = x.succ :=
  Nat.rec rfl (fun _ ih => congrArg Nat.succ ih) x
private theorem norm_value (v : List Nat) (e : ZView) : zvValue v (zvNorm e) = zvValue v e := by
  induction e with
  | lit | var => rfl
  | bump e ih => exact (plusLone _).trans (congrArg Nat.succ ih)
  | add l r il ir =>
    change plusL (zvValue v (zvNorm l)) (zvValue v (zvNorm r)) = plusL (zvValue v l) (zvValue v r)
    rw [il, ir]
theorem zvSound (v : List Nat) (l r p : ZView) (hl : zvNorm l=p) (hr : zvNorm r=p) :
    zvValue v l = zvValue v r :=
  (norm_value v l).symm.trans ((congrArg (zvValue v) (hl.trans hr.symm)).trans (norm_value v r))
