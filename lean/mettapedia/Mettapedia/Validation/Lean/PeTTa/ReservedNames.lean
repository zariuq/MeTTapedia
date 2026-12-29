module

public import Mettapedia.Validation.Lean.PeTTa.LibraryRole
public import Mettapedia.Validation.Lean.PeTTa.Lists

/-!
# The four quotient names belong to the quotient declaration

This reservation is independent of the axiom policy. A negative check visits the entire list even when the name table grows during lookup.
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

namespace ReservedNames

open AxiomGate
open _root_.Lean (Name)
open Mettapedia.Languages.Lean
open LibraryRole.Syntax (spelling registry)
open Serial (Clause)

def reserved : List Name := [Spec.quotName,Spec.quotMkName,Spec.quotLiftName,Spec.quotIndName]

theorem identifies {n : Name} : n ∈ reserved ↔ Spec.isQuotFamily n = true := by
  simp [reserved,Spec.isQuotFamily,or_assoc]

theorem separate {n : Name} (inLibrary : n ∈ official) : Spec.isQuotFamily n = false := by
  simp only [official,List.mem_cons,List.not_mem_nil,or_false] at inLibrary
  rcases inLibrary with rfl|rfl|rfl <;>
    simp [Spec.isQuotFamily,Spec.choiceName,Spec.quotSoundName,Spec.propextName,Spec.quotName,
      Spec.quotMkName,Spec.quotLiftName,Spec.quotIndName]

namespace Syntax

def named (id : Atom) := form "Named" [id]
def query := form "kernel:some" [named (.var "c"),registry reserved]
def guard := Atom.symbol "Reserved"
def push := form "cons" [.var "c",form "kernel:declared" [.var "more"]]
def skip := form "kernel:declared" [.var "more"]
def fromFacts := casesOn (.var "facts")
  [(.expression [],.expression []),
   (form "cons" [AxiomGate.constant (.var "c") (.var "_ps") (.var "_t"),.var "more"],push),
   (form "cons" [.var "_",.var "more"],skip)]

end Syntax

structure Code (p : Program) : Prop where
  names : Intern.NameBuilder p
  someCheck : Definition p "kernel:some" [.var "test",.var "xs"] ListSyntax.any
  reservedName : Clause p "kernel:do" [Syntax.guard,.var "c"] Syntax.query
  named : Clause p "kernel:do" [Syntax.named (.var "c"),.var "parts"] LibraryRole.Syntax.compare
  data : Serial.callable p "Named" = false
  declared : Definition p "kernel:declared" [.var "facts"] Syntax.fromFacts

open Syntax

variable {p : Program} {s u t : State} {b : Subst}
    {c ps ty test x out : Atom} {n k : Name} {ns : List Name} {m : Intern.Table}

/-- A negative scan visits every entry, in order. The stores
before and after a comparison can differ. -/
theorem missed_head {xs : List Atom} (code : Code p)
    (run : Invokes p s "kernel:some" [test,.expression (x::xs)] t [out])
    (neg : out ≠ Effects.boolean true) :
    ∃ mid value, Invokes p s "kernel:do" [test,x] mid [value] ∧
      value ≠ Effects.boolean true ∧
      Invokes p mid "kernel:some" [test,.expression xs] t [out] := by
  obtain ⟨_,_,env,step,arg,chosen,act⟩ :=
    Gives.casesOn (code.someCheck.binary_vars (by decide) run)
  obtain ⟨rfl,rfl⟩ := arg.lookup (v := .expression (x::xs)) rfl
  have found : (env,step) = (ListSyntax.bound "test" test x xs,ListSyntax.anyStep) :=
    Option.some.inj (chosen.symm.trans (by with_unfolding_all rfl))
  cases found
  obtain ⟨_,_,cond,rest⟩ := Gives.branch act
  have call := cond.arguments code.named.dispatch rfl (u := test) (v := x) rfl rfl
  split at rest
  · exact (neg rest.grounded.2).elim
  · rename_i h
    exact ⟨_,_,call,fun e => h (by rw [e,beq_self_eq_true]),
      rest.arguments code.someCheck.dispatch rfl rfl rfl⟩

theorem compared (code : Code p) (view : Intern.Holds m s)
    (path : Intern.Path m (Intern.parts n) c)
    (run : Invokes p s "kernel:do" [named c,spelling k] t [out]) :
    ∃ q, Intern.Extension m s q t ∧ out = Effects.boolean (decide (n = k)) := by
  have action := code.named.invoked (b := [("parts",spelling k),("c",c)]) (by
    simp only [named,matchValue.matchValues,Serial.match_tuple (head := "Named") (by decide),
      Serial.match_fresh (b := []) (name := "c") rfl,bind,Option.bind,
      Serial.match_fresh (b := [("c",c)]) (name := "parts") rfl]) run
  obtain ⟨_,own,other,left,right,rfl⟩ := Gives.equal action
  obtain ⟨rfl,eq⟩ := left.lookup (v := c) rfl
  subst own
  have read := right.argument code.names.root.dispatch rfl (v := spelling k) rfl
  obtain ⟨q,transition,current⟩ := code.names.build view read
  have agrees := (path.more transition.grows).agreement transition.view.toValid (k := k) current
  refine ⟨q,transition,?_⟩
  by_cases same : n = k
  · rw [agrees.mpr same,beq_self_eq_true,decide_eq_true same]
  · have ne := fun (e : c = other) => same (agrees.mp e)
    rw [Bool.eq_false_iff.mpr (fun h => ne (eq_of_beq h)),decide_eq_false same]

theorem absent (code : Code p) (view : Intern.Holds m s)
    (path : Intern.Path m (Intern.parts n) c)
    (run : Invokes p s "kernel:some" [named c,registry ns] t [out])
    (neg : out ≠ Effects.boolean true) : n ∉ ns := by
  induction ns generalizing s m with
  | nil => simp
  | cons k ns ih =>
    obtain ⟨_,_,first,miss,tail⟩ := missed_head code run neg
    obtain ⟨q,next,rfl⟩ := compared (k := k) code view path first
    simp only [List.mem_cons,not_or]
    exact ⟨fun eq => miss (by rw [decide_eq_true eq]),ih next.view (path.more next.grows) tail⟩


theorem literal_names (p : Program) (s : State) (b : Subst) :
    Returns p s b (registry reserved) s [registry reserved] := by
  let root : Returns p s b (.expression [text "Quot"]) s [.expression [text "Quot"]] :=
    .expression (.cons (.grounded _ _ _ _) (.nil _)) (by intro x xs eq; cases eq)
  let child (y : String) : Returns p s b (.expression [text "Quot",text y]) s
      [.expression [text "Quot",text y]] :=
    .expression (.cons (.grounded _ _ _ _) (.cons (.grounded _ _ _ _) (.nil _)))
      (by intro name xs eq; cases eq)
  exact Returns.expression (.cons root (.cons (child "mk")
    (.cons (child "lift") (.cons (child "ind") (.nil _))))) (by intro name xs eq; cases eq)

theorem available (code : Code p) (view : Intern.Holds m s) (path : Intern.Path m (Intern.parts n) c)
    (run : Invokes p s "kernel:do" [Syntax.guard,c] t [out])
    (neg : out ≠ Effects.boolean true) : Spec.isQuotFamily n = false := by
  have action := code.reservedName.invoked (b := [("c",c)]) (by
    cases c <;> with_unfolding_all rfl) run
  obtain ⟨_,_,_,_,tag,names,call⟩ := code.someCheck.dispatch.binary_inv rfl action
  obtain ⟨_,ref,rfl⟩ := Gives.unary rfl code.data tag
  obtain ⟨rfl,rfl⟩ := ref.lookup (v := c) rfl
  obtain ⟨rfl,eq⟩ := names.identify (literal_names _ _ _)
  cases eq
  exact Bool.eq_false_iff.mpr (fun hit => absent code view path call neg (identifies.mpr hit))

theorem empty (code : Code p) (s : State) :
    Applies p s "kernel:declared" [.expression []] s [.expression []] := by
  let start : Subst := [("facts",.expression [])]
  apply code.declared.invoke (b := start) (by with_unfolding_all rfl)
  apply Returns.cases (bound := start) (code := .expression [])
    (Returns.lookup _ _ (a := .expression []) rfl)
  · with_unfolding_all rfl
  · exact .empty _ _ _

theorem single_assumption (code : Code p) (s : State) (c : Atom) :
    Applies p s "kernel:declared" [.expression [assumption c]] s [.expression []] := by
  let rows := Atom.expression [assumption c]
  let start : Subst := [("facts",rows)]
  let next : Subst := [("more",.expression []),("_",assumption c)] ++ start
  apply code.declared.invoke (b := start) (by with_unfolding_all rfl)
  apply Returns.cases (bound := next) (code := skip) (Returns.lookup _ _ (a := rows) rfl)
  · with_unfolding_all rfl
  · exact code.declared.dispatch.unary rfl (Returns.lookup _ _ rfl) (empty code s)

/-- In both modes there is one name to reserve. Recording an
assumption neither adds nor removes a constant declaration. -/
theorem declared (code : Code p) (s : State) (c ps ty : Atom) (extra : Bool) :
    Applies p s "kernel:declared" [batch c ps ty extra] s [.expression [c]] := by
  let tail : Atom := .expression (if extra then [assumption c] else [])
  let rows := batch c ps ty extra
  let start : Subst := [("facts",rows)]
  let next : Subst := [("more",tail),("_t",ty),("_ps",ps),("c",c)] ++ start
  have rest : Applies p s "kernel:declared" [tail] s [.expression []] := by
    cases extra
    · exact empty code s
    · exact single_assumption code s c
  apply code.declared.invoke (b := start) (by with_unfolding_all rfl)
  apply Returns.cases (bound := next) (code := push) (Returns.lookup _ _ (a := rows) rfl)
  · with_unfolding_all rfl
  · exact Returns.cons (.lookup _ _ rfl) (code.declared.dispatch.unary rfl (Returns.lookup _ _ rfl) rest)

theorem check {extra : Bool} (code : Code p)
    (view : Intern.Holds m s) (path : Intern.Path m (Intern.parts n) c)
    (has : b.lookup "facts" = some (batch c ps ty extra))
    (run : Gives p s b ProofPublication.Syntax.names t (Effects.boolean false)) :
    Spec.isQuotFamily n = false := by
  obtain ⟨_,_,_,_,tag,rows,test⟩ := code.someCheck.dispatch.binary_inv rfl run
  obtain ⟨rfl,rfl⟩ := tag.symbol
  have observed := rows.argument code.declared.dispatch rfl has
  obtain ⟨rfl,eq⟩ := observed.identify (declared code _ c ps ty extra)
  cases eq
  obtain ⟨_,_,call,neg,_⟩ := missed_head code test (by decide)
  exact available code view path call neg


/-- The nonstandard case retains the name path for the reservation
test. The other case knows the exact name from the library lookup. -/
theorem classified_batch (lookup : LibraryRole.Code p) (reservedCode : Code p)
    {checked reply claims : Atom} {mid : State} {mode : Profile}
    (view : Intern.Holds m s) (path : Intern.Path m (Intern.parts n) c)
    (role : Invokes p s "kernel:axiom-role" [constant c ps ty] mid [reply])
    (rows : b.lookup "facts" = some (batch c ps ty (!(reply == Effects.boolean true))))
    (names : Gives p mid b ProofPublication.Syntax.names t (Effects.boolean false))
    (gate : AxiomGate.Code p)
    (permitted : Invokes p t "kernel:permission" [mode.name,goal c ps ty claims,
      batch c ps ty (!(reply == Effects.boolean true))] u [checked]) :
    Spec.isQuotFamily n = false ∧
    (!(reply == Effects.boolean true)) = decide (n ∉ official) ∧
    (checked = allow ↔ Spec.axiomAllowed mode.authority n false) ∧
    (n ∈ official → ∃ q start, Intern.Extension m s q start ∧
      LibraryRole.Recognizes p start n c ps ty mid) := by
  have casesAt := LibraryRole.classified lookup view path (LibraryRole.started lookup role)
  have visible : Spec.isQuotFamily n = false := by
    rcases casesAt with ⟨hit,_⟩ | ⟨_,_,q,extendsId⟩
    · exact separate hit
    · exact check reservedCode extendsId.view (path.more extendsId.grows) rows names
  obtain ⟨eq,issued⟩ := LibraryRole.official_only lookup view path role
  have extra : (!(reply == Effects.boolean true)) = decide (n ∉ official) := by
    rw [eq]
    by_cases h : n ∈ official
    · rw [decide_eq_true h,decide_eq_false (not_not.mpr h)]
      rfl
    · rw [decide_eq_false h,decide_eq_true h]
      rfl
  rw [extra] at permitted
  exact ⟨visible,extra,(gate.agreement n visible permitted).2,issued⟩


/-- The permission of a successful proof is the one for its actual
name. The store invariant is needed at the classification boundary.
It is unnecessary to postulate a separate invariant for each missed
name, including misses which allocate new table entries. -/
theorem publication (reader : ProofPublication.Code p) (formation : CheckedAssumptions.Code p)
    (library : LibraryRole.Code p) (reservedCode : Code p)
    {mode : Profile} {i j ks claims : Atom}
    (pending : s.cells "&kernel:asked" = some (goal c ps ty claims))
    (success : Invokes p s "kernel:hear-with" [mode.name,ProofPublication.Syntax.proof i j ks] t [accepted]) :
    ∃ checked afterClaims level afterChecks afterNames after receipt cleared,
      Invokes p s "kernel:sort-of" [i,ty] checked [level] ∧
      Gives p checked (("_l",level)::CheckedAssumptions.Syntax.opened c ps ty
        (CheckedAssumptions.Syntax.initial c ps ty claims i j ks))
        CheckedAssumptions.Syntax.obligations afterClaims (Effects.boolean true) ∧
      Invokes p after "kernel:ask" [.symbol "Nothing"] t [cleared] ∧
      ∀ {table name}, Intern.Holds table afterClaims → Intern.Path table (Intern.parts name) c →
        Spec.axiomAllowed mode.authority name false ∧
        Invokes p afterNames "kernel:declare" [batch c ps ty (decide (name ∉ official))] after [receipt] ∧
        (name ∈ official → ∃ q start, Intern.Extension table afterClaims q start ∧
          LibraryRole.Recognizes p start name c ps ty afterChecks) ∧
        (name ∉ official → mode = .unrestricted) := by
  obtain ⟨mid,lookup,l,verified,reviewed,added,r,a,reply,formed,valid,role,names,gate,declare,clear,openFor⟩ :=
    CheckedAssumptions.published reader formation pending success
  refine ⟨mid,lookup,l,verified,reviewed,added,r,a,formed,valid,clear,?_⟩
  intro table name holds identified
  obtain ⟨_,rows,permission,required⟩ := classified_batch library reservedCode holds identified role
    rfl names reader.gate gate
  rw [rows] at declare
  refine ⟨permission.mp rfl,declare,required,?_⟩
  intro absent
  apply openFor
  intro positive
  rw [positive,beq_self_eq_true,decide_eq_true absent] at rows
  cases rows

end ReservedNames
end Mettapedia.Validation.Lean.PeTTa
