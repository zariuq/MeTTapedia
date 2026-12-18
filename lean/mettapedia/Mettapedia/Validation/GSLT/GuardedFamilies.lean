module

public import Mettapedia.GSLT.Compilation.Correctness.GuardedSources
public import Mettapedia.GSLT.Compilation.Correctness.GuardedComposition
public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation

/-!
# Guarded applications in an open signature

The caller supplies actual object terms for every parameter. A rule
under one binder uses that variable as its argument to the identity
constructor. Each member of a repeated bag asks for a separate proof.
The evidence names the exact child being invoked, its declaration,
its sort arguments and its contextual substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.GuardedFamilies

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (Site Citation Request AssignmentAt)
open FamilyFormation.Replay (Instruction)
open ParametricDecode (Declarations)
open ParametricSource (objects constructors relations ParameterTerms position)
open PremiseValues (Any Item)
open ModuleGrammar

variable {H : Sorts} (d : Declarations H)

abbrev world : Frame (objects d Unit) := ⟨Ty H Unit × Nat,fun name => ([],name.1)⟩

abbrev TyEnv (H : Sorts) := List (Ty H Unit)

def names : DecidableEq (world d).Names := inferInstanceAs (DecidableEq (Ty H Unit × Nat))

/-- Two caller-supplied names, distinct from all declared constructors. -/
def alphabet (s : String) : Option (PremiseValues.Atom (world d)) := do
  let i ← match s with
    | "a" => some 0
    | "b" => some 1
    | _ => none
  let nameSort := if ok : H "Name" = some 0 then Ty.con (V := Unit) "Name" [] ok else .param ()
  return ⟨(nameSort,i),rfl⟩

def guards : GuardedPremises.Interpretation (world d) := by
  letI : DecidableEq (world d).Names := names d
  letI : DecidableEq (Schemes.ofList d.constructors).Site :=
    inferInstanceAs (DecidableEq (Fin d.constructors.length))
  exact ⟨PremiseValues.canonical (world d),alphabet d⟩

variable {Γ : TyEnv H}

def basic : Ty H Unit := .param ()

def nullary (a : Ty H Unit) (name : String) : Option (Item (world d) Γ a) := do
  let i ← position (fun c => c.body.label == name) d.constructors
  let op : Constructor.Operator (constructors d) Unit := .declared ⟨.inl i,fun _ => basic⟩
  if valid : op.arity = [] then
    if ok : op.result = a then
      return .op (.inl ⟨op,ok⟩)
        (castArgsArity (T := ParameterTerms (constructors d) (world d)) valid.symm .nil)
    else none
  else none

def atom (a : Ty H Unit) (i : Nat) : Item (world d) Γ a :=
  let named := match i with
    | 0 => nullary d (Γ := Γ) a "A"
    | 1 => nullary d (Γ := Γ) a "B"
    | _ => none
  named.getD (.op (.inr (.mk (a,i))) .nil)

def nearest (a : Ty H Unit) : (Γ : TyEnv H) → Item (world d) Γ a
  | [] => atom d a 0
  | b :: _ => if h : b = a then .var (h ▸ Var.zero) else atom d a 0


def unary (label : String) (s : Ty H Unit) (arg : Item (world d) Γ basic) :
    Option (Item (world d) Γ s) := do
  let i ← position (fun c => c.body.label == label) d.constructors
  let op : Constructor.Operator (constructors d) Unit := .declared ⟨.inl i,fun _ => basic⟩
  if valid : op.arity = [([],basic)] then
    if ok : op.result = s then
      return .op (.inl ⟨op,ok⟩)
        (castArgsArity (T := ParameterTerms (constructors d) (world d)) valid.symm (.cons arg .nil))
    else none
  else none


def binary (label : String) (s : Ty H Unit) (bs : TyEnv H)
    (l : Item (world d) (bs ++ Γ) s) (r : Item (world d) Γ s) :
    Option (Item (world d) Γ s) := do
  let i ← position (fun c => c.body.label == label) d.constructors
  let op : Constructor.Operator (constructors d) Unit := .declared ⟨.inl i,fun _ => basic⟩
  if valid : op.arity = [(bs,s),([],s)] then
    if ok : op.result = s then
      return .op (.inl ⟨op,ok⟩)
        (castArgsArity (T := ParameterTerms (constructors d) (world d)) valid.symm
          (.cons l (.cons r .nil)))
    else none
  else none

inductive Image
  | applyId
  | identity
  | pair
  | pairOf (first second : Nat)
  | run

def image (tag : Nat) (Γ : TyEnv H) (s : Ty H Unit) :
    Image → Option (Item (world d) Γ s)
  | .applyId => unary d "Id" s (nearest d basic Γ)
  | .identity => some (nearest d s Γ)
  | .pair => binary d "Pair" s [] (nearest d s Γ) (atom d s tag)
  | .pairOf x y => binary d "Pair" s [] (atom d s x) (atom d s y)
  | .run => do
    let body ← binary d "Pair" s [] (Γ := s :: Γ) (.var .zero) (atom d s tag)
    binary d "Run" s [s] body (atom d s tag)

/-- Independent instance data for the source declarations. -/
structure Inputs where
  useBinder : Bool := true
  count : Nat := 2
  tag : Nat := 0
  dependency : Image := .applyId
  simple : Option Image := none
  memberTag : Option Nat := none
  ordered : Option (List Nat) := none

def membersOf (inputs : Inputs) (n : Nat) (Γ : TyEnv H) :
    (e : SortExpr Unit) → (h : e.formed H (fun _ => true)) → Item (world d) Γ ⟨e,h⟩
  | .collection k a,h =>
    let t : Ty H Unit := ⟨a,by simpa only [SortExpr.formed] using h⟩
    let x := membersOf inputs n Γ a t.valid
    PremiseValues.literal k t (List.replicate inputs.count x)
  | e,h =>
    (unary d (Γ := Γ) "Value" ⟨e,h⟩ (atom d basic n)).getD (atom d ⟨e,h⟩ n)

def instanceTerm (inputs : Inputs) (deps scope : TyEnv H) :
    (s : Ty H Unit) → Item (world d) (deps ++ scope) s
  | ⟨.collection k a,h⟩ =>
    match inputs.ordered with
    | some ns =>
      let t : Ty H Unit := ⟨a,by simpa only [SortExpr.formed] using h⟩
      PremiseValues.literal k t (ns.map (atom d t))
    | none => membersOf d inputs (inputs.memberTag.getD inputs.tag) (deps ++ scope) (.collection k a) h
  | s =>
    if !deps.isEmpty then
      (image d inputs.tag (deps ++ scope) s inputs.dependency).getD (atom d s inputs.tag)
    else if let some action := inputs.simple then
      (image d inputs.tag (deps ++ scope) s action).getD (atom d s inputs.tag)
    else if inputs.useBinder && !scope.isEmpty then nearest d s (deps ++ scope)
    else atom d s inputs.tag

def fill (s : Site d) (Ω : TyEnv H) (inputs : Inputs) :
    AssignmentAt d (world d) Ω s.position s.arguments (fun _ => basic) :=
  let decl := (SortInstantiation.change (constructors d) (relations d) (fun _ => basic)).frame
    (ParametricSource.frame (FamilyFormation.Scope d s.position s.arguments))
  fun i => instanceTerm d inputs (decl.arity i).1 Ω (decl.arity i).2

structure Call where
  request : Request d (world d)
  citation : FamilyFormation.Replay.Ticket d (world d)

def issue (s : Site d) (Ω : TyEnv H) (inputs : Inputs) : Call d :=
  let θ := fill d s Ω inputs
  let j := GuardedPremises.supply θ (GuardedPremises.unit (world d)) (GuardedPremises.empty (world d))
    (SortInstantiation.atContext (fun _ => basic) s.body.2)
  Call.mk (HypotheticalJudgments.Sequent.mk Ω [] j)
    (FamilyFormation.Replay.offer d (world d) (.rule s Ω (fun _ => basic) θ))

def certificate (root : Call d) (children : List (Call d)) :
    List (Instruction d (world d)) :=
  .enter root.citation :: children.flatMap (fun x =>
    [.push x.request,.enter x.citation,.yield (),.pop ()]) ++ [.yield ()]

def replay (root : Call d) (moves : List (Instruction d (world d))) : Bool :=
  letI : DecidableEq (world d).Names := names d
  FamilyFormation.Replay.check d (world d) (guards d) root.request moves

def confirms (root : Call d) (children : List (Call d)) : Bool :=
  replay d root (certificate d root children)

theorem confirmed (root : Call d) (children : List (Call d))
    (ok : confirms d root children) :
    FamilyFormation.Derives d (world d) (guards d) root.request := by
  let _ : DecidableEq (world d).Names := names d
  exact FamilyFormation.Replay.checked d (world d) (guards d) root.request _ ok


def readings (text : String) : Option (List ParametricDecode.Context) := do
  let R ← Notation.moduleReader
  let answers ← R.packed ⟨[],text⟩ 4096 (Polymorphic.declarations (fun _ => true))
  return answers.map Prod.snd

def find (ctx : ParametricDecode.Context) (label : String) (Ω : TyEnv (ParametricDecode.heads ctx.families))
    (inputs : Inputs := {}) : Option (Call ctx.signature) := do
  let d := ctx.signature
  let i ← position (fun c => c.body.label == label) d.rules
  let [site] := SortEnumeration.sites ctx.families d i 0 | none
  return issue d site Ω inputs

/-- All six declarations exercise the same reader and formation search.
The identity call under the binder uses that exact binder, and two
equal members of the bag require two successful returns. -/
def sortedCalls (ctx : ParametricDecode.Context) : Option (List (String × Bool)) := do
  let d := ctx.signature
  let eq ← find ctx "Untag" []
  let ret ← find ctx "Return" []
  let openRet ← find ctx "Return" [basic]
  let wrongRet ← find ctx "Return" [basic] { useBinder := false }
  let test ← find ctx "Test" []
  let other ← find ctx "Test" [] { tag := 1 }
  let apply ← find ctx "Apply" []
  let every ← find ctx "Every" []
  let vacuous ← find ctx "Every" [] { count := 0 }
  let pick ← find ctx "Pick" []
  return [
    ("all formations", SortEnumeration.complete ctx.families d 0),
    ("conditional equation", confirms d eq [ret]),
    ("return", confirms d ret []),
    ("test", confirms d test []),
    ("apply under a binder", confirms d apply [openRet]),
    ("every occurrence", confirms d every [test,test]),
    ("empty carrier", confirms d vacuous []),
    ("remainder", confirms d pick []),
    ("missing equation guard", !confirms d eq []),
    ("using a closed context", !confirms d apply [ret]),
    ("substituting a free name for the binder", !confirms d apply [wrongRet]),
    ("one proof for two occurrences", !confirms d every [test]),
    ("wrong second member", !confirms d every [test,other]),
    ("unused proof", !confirms d vacuous [test])]



def positionOf {α : Type} : {xs : List α} → {a : α} → Var xs a → Nat
  | _,_,.zero => 0
  | _,_,.succ v => positionOf v + 1

mutual
def projections {S : Signature} : {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → List Nat
  | _,_,.var v => [positionOf v]
  | _,_,.op _ args => fields args

def fields {S : Signature} : {as : List (MetaArity S)} → {Γ : Ctx S} → Args S as Γ → List Nat
  | _,_,.nil => []
  | _,_,.cons a more => projections a ++ fields more
end

/-- The caller supplies the value at the first binding location.
Choosing the intervening binder would leave a dangling variable. -/
def recordedInputs : FamilyFormation.Replay.Ticket d (world d) → List (List Nat)
  | .hypothesis _ => []
  | .rule s _ _ values =>
    (List.finRange (FamilyFormation.SourceBindings.env s).context.length).map fun i =>
      projections (values i)

def innerEscapes : FamilyFormation.Replay.Ticket d (world d) → Bool
  | .hypothesis _ => false
  | .rule s Ω σ _ =>
    let malformed : FamilyFormation.SourceBindings.Candidate s σ (world d) Ω :=
      fun i => nearest d ((FamilyFormation.SourceBindings.signatureAt s σ).arity i).2
        ((FamilyFormation.SourceBindings.location s σ i).home ++ Ω)
    (FamilyFormation.Replay.receive d (world d) (.rule s Ω σ malformed)).isNone

def freshnessCases (ctx : ParametricDecode.Context) : Option (List (String × Bool)) := do
  let d := ctx.signature
  let apart ← find ctx "Apart" [] { memberTag := some 1 }
  let occurs ← find ctx "Apart" [] {}
  let empty ← find ctx "Apart" [] { count := 0 }
  let all ← find ctx "Bundle" []
  let shift ← find ctx "Shift" [] {dependency := .identity}
  let inward ← find ctx "Inward" [] {dependency := .identity}
  let outward ← find ctx "Outward" [] {dependency := .identity}
  let whole ← find ctx "Whole" []
  let partialCall ← find ctx "Partial" []
  let both ← find ctx "Both" []
  let one ← find ctx "Single" []
  let checks := fun (r : Call d) n => replay d r (.enter r.citation :: List.replicate n .test ++ [.yield ()])
  return [
    ("two fresh names", checks apart 2),
    ("same name", !checks occurs 2),
    ("omitted freshness test", !checks apart 1),
    ("extra freshness test", !checks apart 3),
    ("empty carrier", checks empty 0),
    ("local remainder", confirms d all [one,one]),
    ("missing local remainder", !confirms d all [one]),
    ("bare arrow-valued formal", confirms d whole []),
    ("applied formal returning an arrow", confirms d partialCall []),
    ("both dependency counts", confirms d both [whole]),
    ("wrong functional result", !confirms d both [partialCall]),
    ("weakened source parameter",recordedInputs d shift.citation == [[1]]),
    ("original binding site",confirms d shift []),
    ("dropped binder",innerEscapes d shift.citation),
    ("symmetric outward",recordedInputs d outward.citation == [[0]] && confirms d outward []),
    ("symmetric inward",recordedInputs d inward.citation == [[0]] && confirms d inward [])]



/-- The explicit applications in these equations use a common
assignment on both sides and in the conditional premise. In Capture,
the argument of Echo is the full Run term with an open pair. -/
def contextual (ctx : ParametricDecode.Context) : Option (List (String × Bool)) := do
  let d := ctx.signature
  let app ← find ctx "Apply" [] { dependency := .identity }
  let check ← find ctx "Check" [] { dependency := .identity }
  let ret ← find ctx "Return" []
  let run ← find ctx "Return" [] { simple := some .run }
  let both ← find ctx "Together" [] { dependency := .identity }
  let capture ← find ctx "Capture" [] { dependency := .pair }
  let wrong ← find ctx "Capture" [] { dependency := .identity }
  return [
    ("all contextual formations",SortEnumeration.complete ctx.families d 0),
    ("explicit application", confirms d app []),
    ("application in a reply", confirms d check [ret]),
    ("projection of an open pair", confirms d capture [run]),
    ("captured and supplied arguments", confirms d both [ret]),
    ("the outer variable below two binders and one", fields both.request.conclusion.arguments == [0,1,0]),
    ("wrong reply", !confirms d check [run]),
    ("different open body", !confirms d wrong [run]),
    ("different substitution", !replay d capture (certificate d wrong [run])),
    ("missing conditional child", !confirms d both [])]


/-- The caller used a bag containing A, B and A. Distinct visits have
distinct addresses, including the two visits with the same argument. -/
def bilateral (ctx : ParametricDecode.Context) : Option (List (String × Bool)) := do
  let d := ctx.signature
  let every ← find ctx "Every" [] {ordered := some [0,1,0]}
  let a ← find ctx "Return" [] {simple := some (.pairOf 0 0)}
  let b ← find ctx "Return" [] {simple := some (.pairOf 1 0)}
  return [
    ("typed guarded law",confirms d every [a,b,a]),
    ("lost final member",!confirms d every [a,b]),
    ("different itinerary",!confirms d every [a,a,b]),
    ("unbound right slot",!confirms d every [a,b,b])]

end Mettapedia.Validation.GSLT.GuardedFamilies
