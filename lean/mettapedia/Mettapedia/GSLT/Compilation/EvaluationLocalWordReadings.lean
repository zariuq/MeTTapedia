module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordBeta
public import Mettapedia.GSLT.Control.SestoftReduction
public import Mettapedia.GSLT.Control.LocalStrategyDepth

/-! # Reading the lambda strategies from the actual compiler result

The checks inspect grammar parameters, the beta rule, local rows and
subsidiary availability. Their laws apply to every lambda input and both
physical argument layouts. The comparison uses the reference witness as
its event, with bindings in the order required by the guest matcher.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.SestoftAgreement
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.Sestoft
open Control.AuthoredEvaluation.Named (parameters)
open Control.LocalStrategy (Item Place Word)
abbrev Reading := Control.Sestoft.Reading

def modes : List Reading := [.byName,.byValue,.headSpine,.applicative,.normal,.hybridNormal,.hybridApplicative]
private theorem listed (m : Reading) : m ∈ modes := by cases m <;> decide

def applicationWord (m : Reading) : Word := match m with
  | .byName | .headSpine => [.field "function",.root]
  | .byValue | .applicative => [.field "function",.field "argument",.root]
  | .normal | .hybridNormal => [.field "function" (some m.subsidiary.key),.root,.field "function",.field "argument"]
  | .hybridApplicative => [.field "function" (some m.subsidiary.key),.guarded ⟨"function","Lam",false⟩ "function",
      .field "argument",.root]

def lambdaWord (m : Reading) : Word := if m.underBinder then [.field "body"] else [.root]

def names (s : Bool) : Beta.Names := ⟨"App","Lam","body","argument",s⟩
def witness (s : Bool) : Record Witness := fun _ b a => .rule 0 ((names s).captures b a) []

def ordinary (key : String) := TermParam.simple key (.base "Term")
def appPorts (s : Bool) :=
  if s then [ordinary "argument",ordinary "function"] else [ordinary "function",ordinary "argument"]
def lamPorts := [TermParam.abstraction "body" (.base "Term")]

def available (p : Program) (m : Reading) := (p.catalogue.lookup m.key).isSome

def readsMode (p : Program) (m : Reading) :=
  (p.catalogue.lookup m.key).all fun d =>
    d.values.isNone && (d.rows.lookup "Ok" == some [.root]) &&
    (d.rows.lookup "App" == some (applicationWord m)) && (d.rows.lookup "Lam" == some (lambdaWord m)) &&
    available p m.subsidiary

def check (p : Program) (s : Bool) : Bool :=
  ((parameters p.presentation "App").toOption == some (appPorts s)) &&
  ((parameters p.presentation "Lam").toOption == some lamPorts) &&
  p.presentation.rewrites.map Beta.read == [some (names s)] && modes.all (readsMode p)

structure Laws (p : Program) (s : Bool) : Prop where
  functionFields : parameters p.presentation "App" = .ok (appPorts s)
  bodyField : parameters p.presentation "Lam" = .ok lamPorts
  table : ∃ r, p.presentation.rewrites = [r] ∧ Beta.read r = some (names s)
  mode : ∀ m d, p.catalogue.lookup m.key = some d → d.values = none ∧ d.rows.lookup "Ok" = some [.root] ∧
    d.rows.lookup "App" = some (applicationWord m) ∧ d.rows.lookup "Lam" = some (lambdaWord m) ∧ available p m.subsidiary = true

private theorem toOption_iff {α ε : Type} (r : Except ε α) (a : α) : r.toOption = some a ↔ r = .ok a := by
  cases r <;> simp [Except.toOption]

theorem check_iff (p : Program) (s : Bool) : check p s = true ↔ Laws p s := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,toOption_iff,List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨app,lam⟩,beta⟩,ms⟩
    refine ⟨app,lam,?_,?_⟩
    · cases h : p.presentation.rewrites with
      | nil => simp [h] at beta
      | cons r rs =>
        obtain ⟨one,rfl⟩ := (by simpa [h] using beta : Beta.read r = some (names s) ∧ rs = [])
        exact ⟨r,rfl,one⟩
    · intro m d found
      have valid := ms m (listed m)
      simpa [readsMode,found,and_assoc] using valid
  · intro l
    obtain ⟨r,eq,read⟩ := l.table
    refine ⟨⟨⟨l.functionFields,l.bodyField⟩,by simp [eq,read]⟩,fun m _ => ?_⟩
    cases row : p.catalogue.lookup m.key with
    | none => simp [readsMode,row]
    | some d => simpa [readsMode,row,and_assoc] using l.mode m d row

theorem Laws.subsidiary {p s} (l : Laws p s) {m} (allowed : available p m = true) :
    available p m.subsidiary = true := by
  obtain ⟨d,found⟩ := Option.isSome_iff_exists.mp allowed
  exact (l.mode m d found).2.2.2.2

theorem Laws.accepts {p s} (l : Laws p s) {m} (allowed : available p m = true) (t : Pattern) :
    p.interface.accepts m.key t = true := by
  obtain ⟨d,found⟩ := Option.isSome_iff_exists.mp allowed
  simp [Program.interface,Strategies.interface,Program.strategies,found,(l.mode m d found).1]

theorem Laws.appWord {p s} (l : Laws p s) {m} (allowed : available p m = true) (f a) :
    p.interface.word m.key (app s f a) = applicationWord m := by
  obtain ⟨d,found⟩ := Option.isSome_iff_exists.mp allowed
  simp [Program.interface,Strategies.interface,Strategies.word,Program.strategies,app,found,(l.mode m d found).2.2.1]

theorem Laws.absWord {p s} (l : Laws p s) {m} (allowed : available p m = true) (display b) :
    p.interface.word m.key (lam display b) = lambdaWord m := by
  obtain ⟨d,found⟩ := Option.isSome_iff_exists.mp allowed
  simp [Program.interface,Strategies.interface,Strategies.word,Program.strategies,lam,found,(l.mode m d found).2.2.2.1]

theorem Laws.okWord {p s} (l : Laws p s) {m} (allowed : available p m = true) :
    p.interface.word m.key (.apply "Ok" []) = [.root] := by
  obtain ⟨d,found⟩ := Option.isSome_iff_exists.mp allowed
  simp [Program.interface,Strategies.interface,Strategies.word,Program.strategies,found,(l.mode m d found).2.1]

theorem Laws.funPlace {p s} (l : Laws p s) (f a) : p.interface.locate (app s f a) "function" =
    some (⟨f,fun y => app s y a⟩ : Place Pattern) := by
  cases s <;> simp only [Program.interface,Strategies.interface,Program.strategies,place,app,l.functionFields,
    bind,Except.toOption,Option.bind] <;> rfl

theorem Laws.argPlace {p s} (l : Laws p s) (f a) : p.interface.locate (app s f a) "argument" =
    some (⟨a,fun y => app s f y⟩ : Place Pattern) := by
  cases s <;> simp only [Program.interface,Strategies.interface,Program.strategies,place,app,l.functionFields,
    bind,Except.toOption,Option.bind] <;> rfl

theorem Laws.bodyPlace {p s} (l : Laws p s) (d b) : p.interface.locate (lam d b) "body" =
    some (⟨b,lam d⟩ : Place Pattern) := by
  simp only [Program.interface,Strategies.interface,Program.strategies,place,lam,l.bodyField,bind,Except.toOption,Option.bind]
  rfl

theorem Laws.scan {p s} (l : Laws p s) (t : Pattern) : p.interface.roots t = Beta.contractum (names s) t := by
  obtain ⟨r,rows,ok⟩ := l.table
  exact Beta.scan p rows ok t

theorem root_abs (s : Bool) (d b a) : Beta.contractum (names s) (app s (lam d b) a) =
    [(witness s d b a,Substitution.instantiateBVar a b)] := by
  have found := (Beta.redex_iff (names s) (app s (lam d b) a) b a d).mpr rfl
  simp [Beta.contractum,found,witness]

theorem root_neutral (s : Bool) {f} (neutral : Neutral s f) (a) : Beta.contractum (names s) (app s f a) = [] := by
  cases found : Beta.redex? (names s) (app s f a) with
  | none => simp [Beta.contractum,found]
  | some triple =>
    obtain ⟨d,b,u⟩ := triple
    have eq := (Beta.redex_iff ..).mp found
    have no := neutral.noAbs
    cases s <;> simp [app,names,Beta.Names.app] at eq <;> obtain ⟨rfl,rfl⟩ := eq <;> cases no

theorem root_lam (s : Bool) (d b) : Beta.contractum (names s) (lam d b) = [] := by
  cases s <;> rfl

theorem neutral_head {p : Program} {s f} (n : Neutral s f) :
    p.interface.hasHead f "Lam" = false := by cases n <;> rfl

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.SestoftAgreement
