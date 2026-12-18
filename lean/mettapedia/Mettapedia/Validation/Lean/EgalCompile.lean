module

public import Mettapedia.Validation.Lean.LawCompile
public import Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
public import Mettapedia.Languages.MM0.LeanLogic.NameLabel
public import Std.Data.HashMap

/-!
# Lean declarations as Egal theorems

The first target of `LawCompile`: Megalodon's Egal, through the reading of Lean
in Egal (`Languages/Lean/Egal`, `LeanInEgal.mg` and its library). A sort is
`LeanSort` at the reading of its level, a product is `Pi_`, an abstraction is a
bounded `fun`, application is juxtaposition, and a constant `c` is `Lean`
followed by the reversible label of its name (`NameLabel.encodeNameLabel`).
A closed level is its numeral; `max` and `imax` are `LeanLevelMax` and
`LeanLevelIMax`. A binder at depth `d` binds `x<d>`, so a reading does not
depend on the export's binder names.

The questions of an export come from the export alone (`questions`): for each
definition or theorem `c` its definition (the constant is the value), for a
theorem the formation question `type ∈ LeanSort 0` (named with `__prop`), and
the typing question `constant ∈ type` (named with `__In`). Their proofs are the
membership images of the root nodes of the checked proof graphs (`prove`);
`document_items` says that a compiled document states exactly the questions.

The laws are the per-constant clauses in Egal, through H1's reading; the link
to the Lean-side model is H0, open.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.EgalCompile

open Lean4Lean
open Mettapedia.Validation.Lean.DerivationReplay
open Mettapedia.Validation.Lean.LawCompile
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
open Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
open Mettapedia.Languages.MM0.LeanLogic.NameLabel

/-! ## Egal terms -/

/-- Egal terms of the reading. `loc k` is the local `x<k>` bound at depth `k`. -/
inductive ETerm where
  | loc (k : Nat)
  | c (name : String)
  | num (n : Nat)
  | app (f a : ETerm)
  /-- `fun x<k> => body`, a function of sets. -/
  | fn (k : Nat) (body : ETerm)
  /-- `fun x<k> :e dom => body`, a set. -/
  | lam (k : Nat) (dom body : ETerm)
  /-- `Pi_ x<k> :e dom, body`. -/
  | pi (k : Nat) (dom body : ETerm)
  deriving DecidableEq, Repr, Inhabited

/-! ## Names

A Lean constant `n` is `Lean` followed by its reversible label
(`encodeNameLabel`, which is injective, starts with `_a`, `_d` or `_n`, never
contains `__` and never ends with `_`). Its typing theorem adds `__In` and the
formation theorem of a theorem's type adds `__prop`, as the MM0 labels do. -/

/-- The Egal name of a Lean constant. -/
def constName (n : Lean.Name) : String := "Lean" ++ encodeNameLabel n

/-- The name of a constant's typing theorem. -/
def typingName (n : Lean.Name) : String := constName n ++ "__In"

/-- The name of a theorem's formation theorem. -/
def formationName (n : Lean.Name) : String := constName n ++ "__prop"

/-- The name of a constant's unfolding equation. -/
def unfoldingName (n : Lean.Name) : String := constName n ++ "__unfold"

theorem constName_injective : Function.Injective constName := by
  intro n m h
  exact encodeNameLabel_injective ((String.append_right_inj _).mp h)

/-- `"__"` followed by a suffix after an encoded label is never an encoded label. -/
theorem encodeNameLabel_ne_suffixed (n m : Lean.Name) (suf : String) :
    encodeNameLabel n ≠ encodeNameLabel m ++ ("__" ++ suf) := by
  intro heq
  have hl : (encodeNameLabel n).toList = (encodeNameLabel m).toList ++ '_' :: '_' :: suf.toList := by
    simpa [String.toList_append] using congrArg String.toList heq
  exact noDoubleUnderscore_not_infix (encodeNameLabel_noDoubleUnderscore n) _ _ hl

/-- No typing theorem has the name of a constant. -/
theorem typingName_ne_constName (n m : Lean.Name) : typingName n ≠ constName m := by
  intro h
  have h' : "Lean" ++ encodeNameLabel m = "Lean" ++ (encodeNameLabel n ++ ("__" ++ "In")) := by
    simpa [typingName, constName, String.append_assoc] using h.symm
  exact encodeNameLabel_ne_suffixed m n "In" ((String.append_right_inj _).mp h')

/-- No formation theorem has the name of a constant. -/
theorem formationName_ne_constName (n m : Lean.Name) : formationName n ≠ constName m := by
  intro h
  have h' : "Lean" ++ encodeNameLabel m = "Lean" ++ (encodeNameLabel n ++ ("__" ++ "prop")) := by
    simpa [formationName, constName, String.append_assoc] using h.symm
  exact encodeNameLabel_ne_suffixed m n "prop" ((String.append_right_inj _).mp h')

/-- No formation theorem has the name of a typing theorem. -/
theorem formationName_ne_typingName (n m : Lean.Name) : formationName n ≠ typingName m := by
  intro h
  have h1 : "Lean" ++ (encodeNameLabel n ++ "__prop") = "Lean" ++ (encodeNameLabel m ++ "__In") := by
    simpa [formationName, typingName, constName, String.append_assoc] using h
  have hl := congrArg String.toList ((String.append_right_inj _).mp h1)
  simp only [String.toList_append] at hl
  rcases List.append_eq_append_iff.mp hl with ⟨a', _, h3⟩ | ⟨c', _, h3⟩
  · have hlen := congrArg List.length h3
    simp at hlen
    match a', hlen with
    | [_, _], _ => simp at h3
  · have hlen := congrArg List.length h3
    simp at hlen

theorem typingName_injective : Function.Injective typingName := by
  intro n m h
  exact constName_injective ((String.append_left_inj _).mp h)

theorem formationName_injective : Function.Injective formationName := by
  intro n m h
  exact constName_injective ((String.append_left_inj _).mp h)

/-! ## Reading -/

/-- The proof of a law applied to terms and proofs. -/
def ap (n : String) (args : List (ETerm ⊕ Proof ETerm)) : Proof ETerm := .apply (.name n) args

/-- The reading of a level. A closed numeral `succ^k zero` is `k`. -/
def level : VLevel → Except String ETerm
  | .zero => .ok (.num 0)
  | .succ l => do
    match ← level l with
    | .num n => return .num (n + 1)
    | t => return .app (.c "ordsucc") t
  | .max a b => do return .app (.app (.c "LeanLevelMax") (← level a)) (← level b)
  | .imax a b => do return .app (.app (.c "LeanLevelIMax") (← level a)) (← level b)
  | .param _ => .error "a level parameter: questions over level parameters are outside this fragment"

/-- The reading of a term at depth `d`. -/
def read : Nat → VExpr → Except String ETerm
  | d, .bvar j => if j < d then .ok (.loc (d - 1 - j)) else .error "a loose bound variable"
  | _, .sort l => do return .app (.c "LeanSort") (← level l)
  | _, .const c ls => ls.foldlM (fun t l => do return .app t (← level l)) (.c (constName c))
  | d, .app f a => do return .app (← read d f) (← read d a)
  | d, .lam A b => do return .lam d (← read d A) (← read (d + 1) b)
  | d, .forallE A b => do return .pi d (← read d A) (← read (d + 1) b)

/-- `nat_p n` for a numeral. -/
def natNum : Nat → Proof ETerm
  | 0 => .name "nat_0"
  | 1 => .name "nat_1"
  | 2 => .name "nat_2"
  | n + 1 => ap "nat_ordsucc" [.inl (.num n), .inr (natNum n)]

/-- A closed numeral `succ^k zero`. -/
def numeral? : VLevel → Option Nat
  | .zero => some 0
  | .succ l => (numeral? l).map (· + 1)
  | _ => none

/-- The proof that the reading of a level is a natural number. -/
def levelNat : VLevel → Except String (Proof ETerm)
  | .zero => .ok (natNum 0)
  | .succ a => do
    match numeral? a with
    | some n => return natNum (n + 1)
    | none => return ap "nat_ordsucc" [.inl (← level a), .inr (← levelNat a)]
  | .max a b => do
    return ap "LeanLevelMax_nat" [.inl (← level a), .inr (← levelNat a), .inl (← level b), .inr (← levelNat b)]
  | .imax a b => do
    return ap "LeanLevelIMax_nat" [.inl (← level a), .inr (← levelNat a), .inl (← level b), .inr (← levelNat b)]
  | .param _ => .error "a level parameter: questions over level parameters are outside this fragment"

/-- An equation `lhs = rhs` of readings; `none` when the two are the same term. -/
abbrev Eqn := Option (Proof ETerm)

def refl (t : ETerm) : Proof ETerm := ap "Lean_eq_refl" [.inl t]

/-- `x = z` from `x = y` and `y = z`. -/
def chain (x y z : ETerm) : Eqn → Eqn → Eqn
  | none, q => q
  | p, none => p
  | some p, some q => some (ap "eq_i_tra" [.inl x, .inl y, .inl z, .inr p, .inr q])

def orRefl (t : ETerm) : Eqn → Proof ETerm
  | some p => p
  | none => refl t

/-- `LeanLevelMax m n = max m n` for numerals. -/
def maxNum : Nat → Nat → Proof ETerm
  | 0, n => ap "LeanLevelMax_0_l" [.inl (.num n)]
  | m, 0 => ap "LeanLevelMax_0_r" [.inl (.num m)]
  | m + 1, n + 1 =>
    let inner := ETerm.app (.app (.c "LeanLevelMax") (.num m)) (.num n)
    let step := ap "LeanLevelMax_S_S" [.inl (.num m), .inr (natNum m), .inl (.num n), .inr (natNum n)]
    let rest := ap "f_eq_i" [.inl (.c "ordsucc"), .inl inner, .inl (.num (max m n)), .inr (maxNum m n)]
    ap "eq_i_tra" [.inl (.app (.app (.c "LeanLevelMax") (.num (m + 1))) (.num (n + 1))),
      .inl (.app (.c "ordsucc") inner), .inl (.num (max m n + 1)), .inr step, .inr rest]

/-- A closed level: its reading, its value, and the equation of the reading with
the value's numeral. -/
def norm : VLevel → Except String (ETerm × Nat × Eqn)
  | .zero => .ok (.num 0, 0, none)
  | .succ a => do
    let (t, n, p) ← norm a
    match t, p with
    | .num _, none => return (.num (n + 1), n + 1, none)
    | _, _ => return (.app (.c "ordsucc") t, n + 1,
        some (ap "f_eq_i" [.inl (.c "ordsucc"), .inl t, .inl (.num n), .inr (orRefl t p)]))
  | .max a b => do
    let (ta, m, p) ← norm a
    let (tb, n, q) ← norm b
    let t := ETerm.app (.app (.c "LeanLevelMax") ta) tb
    let mid := ETerm.app (.app (.c "LeanLevelMax") (.num m)) (.num n)
    let cong : Eqn := if p.isNone && q.isNone then none else
      some (ap "f_eq_i_i" [.inl (.c "LeanLevelMax"), .inl ta, .inl (.num m), .inl tb, .inl (.num n),
        .inr (orRefl ta p), .inr (orRefl tb q)])
    return (t, max m n, chain t mid (.num (max m n)) cong (some (maxNum m n)))
  | .imax a b => do
    let (ta, m, p) ← norm a
    let (tb, n, q) ← norm b
    let t := ETerm.app (.app (.c "LeanLevelIMax") ta) tb
    let mid := ETerm.app (.app (.c "LeanLevelIMax") (.num m)) (.num n)
    let cong : Eqn := if p.isNone && q.isNone then none else
      some (ap "f_eq_i_i" [.inl (.c "LeanLevelIMax"), .inl ta, .inl (.num m), .inl tb, .inl (.num n),
        .inr (orRefl ta p), .inr (orRefl tb q)])
    match n with
    | 0 => return (t, 0, chain t mid (.num 0) cong (some (ap "LeanLevelIMax_0" [.inl (.num m)])))
    | n' + 1 =>
      let toMax := ap "LeanLevelIMax_S" [.inl (.num m), .inl (.num n')]
      let maxT := ETerm.app (.app (.c "LeanLevelMax") (.num m)) (.num n)
      return (t, max m n, chain t mid (.num (max m n)) cong
        (chain mid maxT (.num (max m n)) (some toMax) (some (maxNum m n))))
  | .param _ => .error "a level parameter: questions over level parameters are outside this fragment"

/-- The equation of the readings of two equivalent closed levels. -/
def levelEq (l m : VLevel) : Except String (Proof ETerm) := do
  let (tl, a, p) ← norm l
  let (tm, b, q) ← norm m
  unless a = b do throw "the levels of the two sorts are not equivalent"
  if tl = tm then return refl tl
  let back : Eqn := q.map fun q => ap "eq_sym_i" [.inl tm, .inl (.num a), .inr q]
  return orRefl tl (chain tl (.num a) tm p back)

/-! ## The target's conversion -/

/-- Unfold the definitions of Lean constants, and read `ordsucc` of a numeral as
the next numeral. Each step is a conversion of Megalodon's kernel (delta of a
definition, and numerals as `ordsucc` chains); `fuel` bounds the depth. -/
def unfold (defs : String → Option ETerm) : Nat → ETerm → ETerm
  | 0, t => t
  | k + 1, .c n => match defs n with
    | some v => unfold defs k v
    | none => .c n
  | k + 1, .app f a =>
    match unfold defs k f, unfold defs k a with
    | .c "ordsucc", .num n => .num (n + 1)
    | f', a' => .app f' a'
  | k + 1, .fn j b => .fn j (unfold defs k b)
  | k + 1, .lam j D b => .lam j (unfold defs k D) (unfold defs k b)
  | k + 1, .pi j D b => .pi j (unfold defs k D) (unfold defs k b)
  | _, t => t

/-- The depth to which `conv` unfolds. -/
abbrev unfoldFuel : Nat := 10000

/-- Alpha-equivalence: `env` pairs the locals bound on the two sides, innermost
first. A reading names a binder by its depth, so one closed term read at two
depths differs only in the names of its binders. -/
def aeq : List (Nat × Nat) → ETerm → ETerm → Bool
  | env, .loc i, .loc j =>
    match env.find? fun p => p.1 == i || p.2 == j with
    | some (a, b) => a == i && b == j
    | none => i == j
  | _, .c a, .c b => a == b
  | _, .num a, .num b => a == b
  | env, .app f a, .app g b => aeq env f g && aeq env a b
  | env, .fn i b, .fn j b' => aeq ((i, j) :: env) b b'
  | env, .lam i D b, .lam j D' b' => aeq env D D' && aeq ((i, j) :: env) b b'
  | env, .pi i D b, .pi j D' b' => aeq env D D' && aeq ((i, j) :: env) b b'
  | _, _, _ => false

/-- Terms that Megalodon's conversion identifies: alpha-equivalent after unfolding. -/
def conv (defs : String → Option ETerm) (x y : ETerm) : Bool :=
  x == y || aeq [] (unfold defs unfoldFuel x) (unfold defs unfoldFuel y)

/-! ## The law map -/

def L (n : String) (args : List Arg) : Arg := .law n args

/-- The Egal images of the thirteen kinds of nodes. Each law is a theorem of the
checked library or of the Egal preamble; its arguments are its binders and
hypotheses in order. -/
def lawMap : LawMap where
  refl := L "Lean_eq_refl" [.read .left]
  images
    | .var => ⟨.hypothesis, L "Lean_eq_refl" [.read .left]⟩
    | .sortEq => ⟨L "LeanSort_In_LeanSort" [.level .left, .levelNat .left],
        L "f_eq_i" [.const "LeanSort", .level .left, .level .right, .levelEq .left .right]⟩
    | .const => ⟨.typing .left, L "Lean_eq_refl" [.read .left]⟩
    | .defeq => ⟨.typing .left, .unfolding .left⟩
    | .symm => ⟨.byConv .left .right (.mem 0)
          (L "In_eq_l" [.read (.premLeft 0), .read (.premRight 0), .read .type, .eqn 0, .mem 0]),
        L "eq_sym_i" [.read (.premLeft 0), .read (.premRight 0), .eqn 0]⟩
    | .trans => ⟨.mem 0, .byConv .left (.premRight 0) (.eqn 1) (.byConv (.premRight 0) .right (.eqn 0)
          (L "eq_i_tra" [.read .left, .read (.premRight 0), .read .right, .eqn 0, .eqn 1]))⟩
    | .app => ⟨L "LeanApp" [.read (.dom (.premType 0)), .readBody (.body (.premType 0)), .read (.premLeft 0),
          .mem 0, .read (.premLeft 1), .mem 1],
        L "Lean_app_cong" [.read (.premLeft 0), .read (.premRight 0), .read (.premLeft 1), .read (.premRight 1),
          .eqn 0, .eqn 1]⟩
    | .lam => ⟨L "LeanLam" [.read (.premLeft 0), .readBody (.body .type), .readBody (.body .left), .memUnder 1],
        .byConv (.premLeft 0) (.premRight 0)
          (L "lam_ext" [.read (.premLeft 0), .readBody (.body .left), .readBody (.body .right), .eqnUnder 1])
          (L "Lean_lam_cong" [.read (.premLeft 0), .read (.premRight 0), .eqn 0, .readBody (.body .left),
            .readBody (.body .right), .eqnUnder 1])⟩
    | .pi => ⟨L "LeanPi_LeanSort_In" [.level (.premType 0), .levelNat (.premType 0), .level (.premType 1),
          .levelNat (.premType 1), .read (.premLeft 0), .mem 0, .readBody (.body .left), .memUnder 1],
        .byConv (.premLeft 0) (.premRight 0)
          (L "Pi_family_eq" [.read (.premLeft 0), .readBody (.body .left), .readBody (.body .right), .eqnUnder 1])
          (L "Lean_Pi_cong" [.read (.premLeft 0), .read (.premRight 0), .eqn 0, .readBody (.body .left),
            .readBody (.body .right), .eqnUnder 1])⟩
    | .conv => ⟨.byConv (.premLeft 0) (.premRight 0) (.mem 1)
          (L "In_eq_r" [.read .left, .read (.premLeft 0), .read .type, .eqn 0, .mem 1]),
        .eqn 1⟩
    | .beta => ⟨L "LeanApp" [.read (.dom (.fn .left)), .readBody (.premType 0), .read (.fn .left),
          L "LeanLam" [.read (.dom (.fn .left)), .readBody (.premType 0), .readBody (.body (.fn .left)), .memUnder 0],
          .read (.arg .left), .mem 1],
        L "LeanBeta" [.read (.dom (.fn .left)), .readBody (.body (.fn .left)), .read (.arg .left), .mem 1]⟩
    | .eta => ⟨L "Lean_eta_In" [.read (.dom .type), .readBody (.body .type), .read .right, .mem 0],
        L "LeanEta" [.read (.dom .type), .readBody (.body .type), .read .right, .mem 0]⟩
    | .proofIrrel => ⟨.mem 1,
        L "LeanProp_proof_irrelevant" [.read .type,
          L "In_eq_r" [.read .type, .read (.premType 0), .const "LeanProp", L "LeanSort_0" [], .mem 0],
          .read .left, .mem 1, .read .right, .mem 2]⟩

/-- The Egal printer, given the definitions of the Lean constants so far. -/
def printer (defs : String → Option ETerm) : Printer where
  Tm := ETerm
  read := read
  readBody d e := do return .fn d (← read (d + 1) e)
  level := level
  levelNat := levelNat
  levelEq := levelEq
  conv := conv defs
  const := .c
  typing c ls := do
    unless ls.isEmpty do throw s!"{c}: a constant at levels is outside this fragment"
    return .name (typingName c)
  unfolding c ls := do
    unless ls.isEmpty do throw s!"{c}: a constant at levels is outside this fragment"
    return .name (unfoldingName c)

/-- The Egal target. -/
def target (defs : String → Option ETerm) : Target := LawMap.target (printer defs) lawMap

/-! ## Text -/

def ETerm.atomic : ETerm → Bool
  | .loc _ | .c _ | .num _ => true
  | _ => false

def ETerm.text : ETerm → String
  | .loc k => s!"x{k}"
  | .c n => n
  | .num n => toString n
  | .app f a => f.text ++ " " ++ (if a.atomic then a.text else
      match a with
      | .app .. => "(" ++ a.text ++ ")"
      | _ => a.text)
  | .fn k b => s!"(fun x{k} => {b.text})"
  | .lam k D b => s!"(fun x{k} :e {D.text} => {b.text})"
  | .pi k D b => s!"(Pi_ x{k} :e {D.text}, {b.text})"

/-- A term as an argument. -/
def ETerm.argText (t : ETerm) : String :=
  match t with
  | .app .. => "(" ++ t.text ++ ")"
  | _ => t.text

def stmtDepth {Tm : Type} : Stmt Tm → Nat
  | .mem ctx _ _ | .eqn ctx _ _ => ctx.length

def stmtText : Stmt ETerm → String
  | .mem ctx a T => hyps ctx ++ s!"{a.text} :e {T.text}"
  | .eqn ctx a b => hyps ctx ++ s!"{a.text} = {b.text}"
where
  hyps (ctx : List ETerm) : String :=
    String.join (ctx.zipIdx.map fun (D, k) => s!"forall x{k}, x{k} :e {D.text} -> ")

/-- How often each shared proof is used, its body visited once. -/
def countUses : Proof ETerm → StateM (Std.HashMap Nat Nat) Unit
  | .name _ | .hyp _ => pure ()
  | .apply f args => do countUses f; countArgs args
  | .under _ b => countUses b
  | .share key _ body => do
    let m ← get
    match m[key]? with
    | some n => set (m.insert key (n + 1))
    | none => set (m.insert key 1); countUses body
where
  countArgs : List (ETerm ⊕ Proof ETerm) → StateM (Std.HashMap Nat Nat) Unit
    | [] => pure ()
    | .inl _ :: rest => countArgs rest
    | .inr p :: rest => do countUses p; countArgs rest

def proofAtomic {Tm : Type} : Proof Tm → Bool
  | .name _ | .hyp _ => true
  | _ => false

/-- The claims of a proof, in the order they are needed, and their uses. -/
structure Claims where
  lines : Array String := #[]
  uses : Std.HashMap Nat String := {}

/-- The applications of a claim of depth `d` to the locals and hypotheses. -/
def localArgs (d : Nat) : String := String.join ((List.range d).map fun k => s!" x{k} H{k}")

def localBinders (d : Nat) : String := String.join ((List.range d).map fun k => s!" x{k} H{k}")

/-- The text of a proof, and whether it needs parentheses as an argument. A proof
used at least twice is stated once as a claim. -/
def render (counts : Std.HashMap Nat Nat) : Proof ETerm → StateT Claims (Except String) (String × Bool)
  | .name n => pure (n, false)
  | .hyp k => pure (s!"H{k}", false)
  | .apply f args => do
    let (ft, _) ← render counts f
    let as ← renderArgs counts args
    if as.isEmpty then return (ft, false) else return (ft ++ String.join (as.map (" " ++ ·)), true)
  | .under k b => do
    let (bt, _) ← render counts b
    return (s!"(fun x{k} H{k} => {bt})", false)
  | .share key stmt body => do
    if counts.getD key 0 < 2 || proofAtomic body then render counts body
    else
      match (← get).uses[key]? with
      | some use => return (use, use.contains ' ')
      | none =>
        let (bt, _) ← render counts body
        let st ← liftM (m := Except String) stmt.get
        let d := stmtDepth st
        let use := s!"N{key}" ++ localArgs d
        let given := if d = 0 then bt else s!"(fun{localBinders d} => {bt})"
        modify fun c => { c with
          lines := c.lines.push s!"claim N{key}: {stmtText st}.\n\{ exact {given}. }"
          uses := c.uses.insert key use }
        return (use, d > 0)
where
  renderArgs (counts : Std.HashMap Nat Nat) :
      List (ETerm ⊕ Proof ETerm) → StateT Claims (Except String) (List String)
    | [] => pure []
    | .inl t :: rest => do return t.argText :: (← renderArgs counts rest)
    | .inr p :: rest => do
      let (pt, paren) ← render counts p
      return (if paren then s!"({pt})" else pt) :: (← renderArgs counts rest)

/-! ## Questions and documents -/

/-- A question of an export: a definition, or a statement to prove. -/
inductive Item where
  | define (name : String) (value : ETerm)
  | ask (name : String) (stmt : Stmt ETerm)

/-- The statement of an item, as it is printed. -/
def Item.statement : Item → String
  | .define n v => s!"Definition {n} : set := {v.text}."
  | .ask n s => s!"Theorem {n} : {stmtText s}."

def Item.name : Item → String
  | .define n _ | .ask n _ => n

/-- The questions of one declaration, from the export alone: its definition,
the formation of a theorem's type in `LeanSort 0`, and the typing of the value. -/
def declQuestions (d : ArenaDecl) : Except String (List Item) := do
  unless d.levelParams.isEmpty do
    throw s!"{d.name}: a declaration with level parameters is outside this fragment"
  let n := constName d.name
  match d with
  | .defn x => return [.define n (← read 0 x.value), .ask (typingName d.name) (.mem [] (.c n) (← read 0 x.type))]
  | .thm x => return [.define n (← read 0 x.value),
      .ask (formationName d.name) (.mem [] (← read 0 x.type) (← read 0 (.sort .zero))),
      .ask (typingName d.name) (.mem [] (.c n) (← read 0 x.type))]
  | _ => throw s!"{d.name}: only definitions and theorems are in this fragment"

/-- The questions of an export, from the export alone. -/
def questions (ds : List ArenaDecl) : Except String (List Item) := do
  let items := (← ds.mapM declQuestions).flatten
  let names := items.map Item.name
  unless names.eraseDups.length = names.length do throw "two questions have one name"
  return items

/-- The proof graphs of a declaration: the formation of a theorem's type, and the
typing of its value. -/
structure Graphs where
  formation : Array Step
  value : Array Step

/-- The proofs of the questions of an export, in their order (`none` for a
definition), from the checked proof graphs: each is the membership image of the
graph's root. -/
def prove (ds : List ArenaDecl) (gs : List Graphs) : Except String (List (Option (Proof ETerm))) := do
  unless ds.length = gs.length do throw s!"{ds.length} declarations but {gs.length} evidence records"
  let mut prior := Prefix.empty
  let mut defs : Std.HashMap String ETerm := {}
  let mut out : Array (Option (Proof ETerm)) := #[]
  for (d, g) in ds.zip gs do
    let label := d.name.toString
    let blocks : BlockMap := fun _ => none
    let s ← match prior.build blocks [d] with
      | .ok [s] => pure s
      | _ => throw s!"{label}: public statement or reserved name conflict"
    unless s.letClaims.isEmpty do throw s!"{label}: let annotations are outside this fragment"
    let some v := s.decl.value? | throw s!"{label}: only definitions and theorems are in this fragment"
    let u := s.decl.levelParams.length
    unless u = 0 do throw s!"{label}: a declaration with level parameters is outside this fragment"
    let n := constName d.name
    let env := prior.environment
    let table := defs
    let X := target fun c => table[c]?
    out := out.push none
    if let some fc := s.formation? then
      let some node := compile X env u fc.facts prior.envClosed prior.lookup [] g.formation
        | throw s!"{label}: the compiler's graph walk refuses the formation proof"
      let some (_, side) := node.as X env u fc.facts s.decl.type s.decl.type (.sort .zero)
        | throw s!"{label}: the formation graph concludes another judgment"
      let sd : PSide ETerm ← side
      out := out.push (some (← sd.mem.get))
    let some node := compile X env u s.facts prior.envClosed prior.lookup [] g.value
      | throw s!"{label}: the compiler's graph walk refuses the proof"
    let some (_, side) := node.as X env u s.facts v v s.decl.type
      | throw s!"{label}: the proof graph concludes another judgment"
    let sd : PSide ETerm ← side
    out := out.push (some (← sd.mem.get))
    defs := defs.insert n (← read 0 v)
    let some entry := AdmittedEntry.ofDeclWithBlocks blocks d
      | throw s!"{label}: missing installed record"
    if ok : checkAdmittedEntryClosed entry then
      prior := prior.next s entry (checkAdmittedEntryClosed_sound ok)
    else throw s!"{label}: unclosed declaration"
  return out.toList

/-- A compiled document: the questions of an export and their proofs. -/
structure Doc where
  items : List Item
  proofs : List (Option (Proof ETerm))

/-- The document of an export and its proof graphs. -/
def document (ds : List ArenaDecl) (gs : List Graphs) : Except String Doc := do
  let items ← questions ds
  let proofs ← prove ds gs
  if proofs.length = items.length then return ⟨items, proofs⟩
  else throw "the proofs do not match the questions"

/-- A compiled document states exactly the questions of its export, which do
not depend on the proof graphs, and has one proof slot per question. -/
theorem document_items {ds : List ArenaDecl} {gs : List Graphs} {d : Doc}
    (h : document ds gs = .ok d) : questions ds = .ok d.items ∧ d.proofs.length = d.items.length := by
  unfold document at h
  cases hq : questions ds with
  | error e => simp [hq] at h; cases h
  | ok items =>
    cases hp : prove ds gs with
    | error e => simp [hq, hp] at h; cases h
    | ok proofs =>
      simp only [hq, hp] at h
      change (if proofs.length = items.length then pure (⟨items, proofs⟩ : Doc)
        else throw "the proofs do not match the questions") = Except.ok d at h
      split at h
      · rename_i hl
        cases h
        exact ⟨rfl, hl⟩
      · cases h

/-- A theorem: its statement, its claims and its proof. -/
def theoremText (it : Item) (p : Proof ETerm) : Except String String := do
  let ((), counts) := (countUses p).run {}
  let ((root, _), cl) ← (render counts p).run {}
  return it.statement ++ "\n" ++ String.join (cl.lines.toList.map (· ++ "\n")) ++ s!"exact {root}.\nQed.\n"

/-- The text of a document: each question's statement, then its proof. -/
def Doc.text (d : Doc) : Except String String := do
  let mut out := ""
  for (it, p) in d.items.zip d.proofs do
    match it, p with
    | .define .., none => out := out ++ it.statement ++ "\n"
    | .ask .., some pr => out := out ++ (← theoremText it pr)
    | _, _ => throw s!"{it.name}: a question without its proof"
  return out

/-- The questions of an export, as printed, without proofs. -/
def questionsText (items : List Item) : String :=
  String.join (items.map (·.statement ++ "\n"))

end Mettapedia.Validation.Lean.EgalCompile
