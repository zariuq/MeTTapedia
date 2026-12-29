module

public import Mettapedia.Validation.Lean.PeTTa.CheckedAssumptions

/-!
# Lookup of a standard axiom through its interned name

The name table can grow during lookup. A hit commits to the statement at that name. Failure to match its type cannot restart the search as an arbitrary assumption.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace LibraryRole

open AxiomGate
open _root_.Lean (Name)

namespace Syntax

def declaration (arity term needed : Atom) := form "Axiom" [arity,term,needed]
def issued := form "axiom:statement" [.var "parts"]
def standard := form "kernel:from-library" [.var "c",.var "arity",.var "e"]
def expected := declaration (.var "arity") (.var "e") (.var "needed")
def installed := form "kernel:every" [.symbol "Installed",.var "needed"]
def guard := form "if" [installed,Effects.boolean true,form "empty" []]
def admit := form "let*" [.expression [.expression [expected,issued],
  .expression [.var "constant",standard]],guard]
def rest := form "kernel:of-library" [.var "constant",.var "more"]
def compare := form "==" [.var "c", form "kernel:name" [.var "parts"]]
def test := form "if" [compare,admit,rest]
def fields := constant (.var "c") (.var "_ps") (.var "_t")
def step := form "let" [fields,.var "constant",test]
def pair := form "cons" [.var "parts",.var "more"]
def body := casesOn (.var "known") [(.expression [],Effects.boolean false),(pair,step)]

def spelling (n : Name) : Atom := .expression (Intern.parts n)
def registry (ns : List Name) : Atom := .expression (ns.map spelling)
def search := form "kernel:of-library" [.var "constant",registry official]
def columns (c ps ty : Atom) (b : Subst) : Subst :=
  [("_t",ty),("_ps",ps),("c",c)] ++ b
end Syntax

structure Code (p : Program) : Prop where
  names : Intern.NameBuilder p
  role : Definition p "kernel:axiom-role" [.var "constant"] Syntax.search
  sequence : Definition p "kernel:of-library" [.var "constant",.var "known"] Syntax.body
  statement : FunctionAt p "axiom:statement" 1
  render : FunctionAt p "kernel:from-library" 3
  every : FunctionAt p "kernel:every" 2

open Syntax

variable {p : Program} {s u t : State} {b env : Subst}
    {c ps ty a out : Atom} {n k : Name} {ns : List Name}

theorem triple {tag x y z : String} (plain : tag ≠ "cons")
    (first : b.lookup x = none) (second : ∀ i, Subst.lookup ((x,i)::b) y = none)
    (third : ∀ i j, Subst.lookup ((y,j)::(x,i)::b) z = none)
    (found : matchBinding b (form tag [.var x,.var y,.var z]) a = some env) :
    ∃ i j k, a = form tag [i,j,k] ∧ env = (z,k)::(y,j)::(x,i)::b := by
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro a eq; simp [form] at eq)] at found
  obtain ⟨values,rfl,matchCols⟩ := Serial.match_fields plain found
  have length := (Eval.matchValues_length matchCols).symm
  match values with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at length
  | [i,j,k] =>
    simp only [matchValue.matchValues,Serial.match_fresh first,bind,Option.bind,
      Serial.match_fresh (second i),Serial.match_fresh (third i j)] at matchCols
    exact ⟨i,j,k,rfl,(Option.some.inj matchCols).symm⟩

/-- Recognition requires both the whole constant returned by the
library and a positive check of its prerequisites. -/
def Recognizes (p : Program) (s : State) (n : Name) (c ps ty : Atom) (t : State) : Prop :=
  ∃ first second arity term needed,
    Invokes p s "axiom:statement" [spelling n] first [declaration arity term needed] ∧
    Invokes p first "kernel:from-library" [c,arity,term] second [constant c ps ty] ∧
    Invokes p second "kernel:every" [.symbol "Installed",needed] t [Effects.boolean true]

theorem recognized_at (code : Code p)
    (has : b.lookup "constant" = some (constant c ps ty)) (id : b.lookup "c" = some c)
    (parts : b.lookup "parts" = some (spelling n))
    (fresh : b.lookup "arity" = none)
    (term : b.lookup "e" = none)
    (required : b.lookup "needed" = none)
    (action : Gives p s b admit t out) : Recognizes p s n c ps ty t ∧ out = Effects.boolean true := by
  have expand := Gives.lets (e := form "let" [expected,issued,
    form "let" [.var "constant",standard,guard]]) action rfl
  obtain ⟨_,result,_,read,matched,more⟩ := Gives.bind expand
  obtain ⟨arity,term',need,rfl,rfl⟩ :=
    triple (tag := "Axiom") (x := "arity") (y := "e") (z := "needed") (by decide)
      fresh (by intros; exact term) (by intros; exact required) matched
  have library := read.argument code.statement rfl parts
  obtain ⟨_,value,_,written,same,next⟩ := Gives.bind more
  have rendered := three_arguments code.render rfl written (x := c) (y := arity) (z := term')
    id rfl rfl
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro a eq; cases eq),
    Serial.match_bound (b := ("needed",need)::("e",term')::("arity",arity)::b) (key := "constant") (a := constant c ps ty) has] at same
  split at same
  · rename_i eq
    subst value
    cases same
    obtain ⟨_,_,test,taken⟩ := Gives.branch next
    obtain ⟨_,_,_,_,tag,args,checked⟩ := code.every.binary_inv rfl test
    obtain ⟨rfl,rfl⟩ := tag.symbol
    obtain ⟨rfl,rfl⟩ := args.lookup (v := need) rfl
    split at taken
    · rename_i h
      rw [eq_of_beq h] at checked
      obtain ⟨rfl,rfl⟩ := taken.grounded
      exact ⟨⟨_,_,_,_,_,library,rendered,checked⟩,rfl⟩
    · exact taken.no_empty.elim
  · contradiction


/-- The order on the wire is the order in the lookup. The argument
consists exclusively of data, even when the program defines functions
whose names happen to be components of a library name. -/
theorem literal_registry (p : Program) (s : State) (b : Subst) :
    Returns p s b (registry official) s [registry official] := by
  let single (str : String) : Returns p s b (.expression [text str]) s [.expression [text str]] :=
    .expression (.cons (.grounded _ _ _ _) (.nil _)) (by intro x xs eq; cases eq)
  let pair (x y : String) : Returns p s b (.expression [text x,text y]) s
      [.expression [text x,text y]] :=
    .expression (.cons (.grounded _ _ _ _) (.cons (.grounded _ _ _ _) (.nil _)))
      (by intro name xs eq; cases eq)
  exact Returns.expression (.cons (single "propext")
    (.cons (pair "Classical" "choice") (.cons (pair "Quot" "sound") (.nil _))))
    (by intro name xs eq; cases eq)

theorem started (code : Code p)
    (run : Invokes p s "kernel:axiom-role" [constant c ps ty] t [out]) :
    Invokes p s "kernel:of-library" [constant c ps ty,registry official] t [out] := by
  obtain ⟨_,_,_,_,left,right,inv⟩ :=
    code.sequence.dispatch.binary_inv rfl (code.role.unary_var run)
  obtain ⟨rfl,rfl⟩ := left.lookup (v := constant c ps ty) rfl
  obtain ⟨rfl,eq⟩ := right.identify (literal_registry _ _ _)
  cases eq
  exact inv

def base (c ps ty : Atom) (ns : List Name) : Subst :=
  [("known",registry ns),("constant",constant c ps ty)]
def localScope (c ps ty : Atom) (k : Name) (ns : List Name) : Subst :=
  columns c ps ty (("more",registry ns)::("parts",spelling k)::base c ps ty (k::ns))

theorem lookup_step (code : Code p)
    (run : Invokes p s "kernel:of-library" [constant c ps ty,registry (k::ns)] t [out]) :
    Gives p s (localScope c ps ty k ns) test t out := by
  obtain ⟨_,_,_,_,read,chosen,act⟩ := Gives.casesOn (code.sequence.binary_vars (by decide) run)
  obtain ⟨rfl,rfl⟩ := read.lookup (v := registry (k::ns)) rfl
  rcases Serial.select_cons chosen with ⟨empty,_⟩ | ⟨_,last⟩
  · cases (Serial.match_empty empty).1
  obtain ⟨matched,rfl⟩ := Serial.select_single last
  have found : matchValue (base c ps ty (k::ns)) Syntax.pair (registry (k::ns)) =
      some (("more",registry ns)::("parts",spelling k)::base c ps ty (k::ns)) := by
    rw [Syntax.pair,registry,List.map_cons,Serial.match_cons_pair,
      Serial.match_fresh (b := base c ps ty (k::ns)) (name := "parts") rfl]
    exact Serial.match_fresh (name := "more") (b := ("parts",spelling k)::base c ps ty (k::ns))
      (by rfl) _
  cases Option.some.inj (matched.symm.trans found)
  obtain ⟨_,_,_,read,bound,res⟩ := Gives.bind act
  obtain ⟨rfl,rfl⟩ := read.lookup (v := constant c ps ty) rfl
  obtain ⟨i,j,z,eq,rfl⟩ :=
    triple (tag := "Constant") (x := "c") (y := "_ps") (z := "_t") (by decide)
      rfl (fun _ => rfl) (fun _ _ => rfl) bound
  cases eq
  exact res


/-- Exhaustion here means the end of the finite registry. It is
different from failure to check a statement at a matching name. -/
theorem classified (code : Code p) {m : Intern.Table}
    (view : Intern.Holds m s) (path : Intern.Path m (Intern.parts n) c)
    (run : Invokes p s "kernel:of-library" [constant c ps ty,registry ns] t [out]) :
    (n ∈ ns ∧ out = Effects.boolean true ∧
      ∃ q start, Intern.Extension m s q start ∧ Recognizes p start n c ps ty t) ∨
    (n ∉ ns ∧ out = Effects.boolean false ∧ ∃ q, Intern.Extension m s q t) := by
  induction ns generalizing s m with
  | nil =>
    obtain ⟨_,_,_,_,read,chosen,act⟩ := Gives.casesOn (code.sequence.binary_vars (by decide) run)
    obtain ⟨rfl,rfl⟩ := read.lookup (v := registry []) rfl
    rcases Serial.select_cons chosen with ⟨_,rfl⟩ | ⟨miss,_⟩
    · obtain ⟨rfl,rfl⟩ := act.grounded
      exact .inr ⟨by simp,rfl,m,.refl view⟩
    · simp [registry,matchValue,matchValue.matchValues] at miss
  | cons k ns ih =>
    obtain ⟨_,_,equality,next⟩ := (lookup_step code run).branch
    obtain ⟨_,own,other,left,right,rfl⟩ := equality.equal
    obtain ⟨rfl,equalId⟩ := left.lookup (v := c) rfl
    subst own
    have lookup := right.argument code.names.root.dispatch rfl (v := spelling k) rfl
    obtain ⟨q,transition,matched⟩ := code.names.build view lookup
    have current := path.more transition.grows
    have same := current.agreement transition.view.toValid (k := k) matched
    by_cases found : n = k
    · have eq := same.mpr found
      subst k other
      simp only [beq_self_eq_true, ↓reduceIte] at next
      obtain ⟨fact,yes⟩ := recognized_at (c := c) (ps := ps) (ty := ty) (n := n)
        code rfl rfl rfl rfl rfl rfl next
      exact .inl ⟨List.mem_cons_self,yes,_,_,transition,fact⟩
    · have ne : (c == other) = false :=
        Bool.eq_false_iff.mpr (fun h => found (same.mp (eq_of_beq h)))
      rw [ne,ite_eq_right (by decide)] at next
      have cont := next.arguments code.sequence.dispatch rfl
        (u := constant c ps ty) (v := registry ns) rfl rfl
      rcases ih transition.view current cont with ⟨mem,yes,_,_,step,fact⟩ | ⟨absent,no,_,step⟩
      · exact .inl ⟨List.mem_cons_of_mem k mem,yes,_,_,transition.trans step,fact⟩
      · exact .inr ⟨by simp [found,absent],no,_,transition.trans step⟩

theorem official_only (code : Code p) {m : Intern.Table}
    (view : Intern.Holds m s) (path : Intern.Path m (Intern.parts n) c)
    (run : Invokes p s "kernel:axiom-role" [constant c ps ty] t [out]) :
    out = Effects.boolean (decide (n ∈ official)) ∧
    (n ∈ official → ∃ q start, Intern.Extension m s q start ∧ Recognizes p start n c ps ty t) := by
  rcases classified code view path (started code run) with ⟨mem,rfl,fact⟩ | ⟨absent,rfl,_⟩
  · exact ⟨by simp [mem],fun _ => fact⟩
  · exact ⟨by simp [absent],fun h => (absent h).elim⟩

end LibraryRole
end Mettapedia.Validation.Lean.PeTTa
