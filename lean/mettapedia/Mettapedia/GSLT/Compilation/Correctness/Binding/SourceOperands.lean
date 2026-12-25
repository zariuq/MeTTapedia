module

public import Mettapedia.GSLT.Compilation.Correctness.Binding.FormationDepth
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionNative
public import Mettapedia.GSLT.Compilation.Correctness.LiteralHeads
public import Mettapedia.GSLT.Compilation.Correctness.Binding.ApplicationFormation
public import Mettapedia.GSLT.Compilation.Correctness.IndCompiler

/-!
# Typed operands for declarations and provider tables

Read the sort and value of each operand in the selected telescope.
A collection's element annotation must agree even when it is empty.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SourceOperands

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments
open LbnfDecode (Decode)
open Motion (Theory Query Record Ticket)

variable (T : Motion.Theory)

def natural : Atom → Decode Nat
  | .grounded (.int i) => if i < 0 then throw "negative position" else return i.toNat
  | _ => throw "expected a position"

def kind : String → Decode CollType
  | "Vec" => return .vec
  | "HashSet" => return .hashSet
  | "HashBag" => return .hashBag
  | _ => throw "unknown collection family"

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation (Tm liftClosed rename wk)

def binder (s : String) : Decode (Option String) := do
  if s == "lam" then return none
  unless s.endsWith "." && s.length > 1 do throw "expected a binder"
  return some (s.dropEnd 1).toString

def group (width : Nat) (p : Pattern) : Decode Pattern := do
  let mut head := p
  let mut names := []
  for _ in [:width] do
    let .lambda name tail := head | throw "too few abstractions for the group"
    if let some x := name then names := x :: names
    head := tail
  unless names.isEmpty || names.length == width do throw "partially named group"
  return .multiLambda width names.reverse head

/-- A bare collection operator is printed with its members as fields.
Restore its single structural collection argument at the declared type.
A wrapped constructor already has the ordinary application spelling. -/
def carrier (label : String) : Option (CollType × Term 0) := do
  let some op := constructor T.entry label | none
  let declarations := T.source.parts.flatMap fun
    | .objects (.terms rs _ _) => rs
    | _ => []
  guard (op.before.arity = 1)
  let a ← slotTypeAt op.before.arguments 0
  let (j,t) ← collElement? a
  if let some decl := declarations.find? (·.label == label) then
    let [.simple _ (.collection k _)] := decl.bareParams | none
    guard (j == k)
  return (j,t)

def boundName (n : Nat) (names : List (Option String)) (x : String) : Decode (Pattern × Term n) := do
    let some i := (if x.startsWith "^" then (x.drop 1).toString.toNat?
                   else names.findIdx? (· == some x)) | throw s!"unbound name {x}"
    if x.startsWith "^" && x != s!"^{i}" then throw "noncanonical bound index"
    if h : i < n then return (.bvar i,.var ⟨i,h⟩) else throw "index escapes the scope"

/-- A free object supplies its type and spelling. Authored constructor
heads cannot refer to this private row. -/
def freeText : Atom → Option String
  | .symbol s | .grounded (.string s) => some s
  | _ => none

def nominal (sort word : Atom) : Option String := do
  Motion.nominal? T.entry (← freeText sort) (← freeText word)

/-- A scalar has no constructor head. Use the same disjoint code as
the literal-carrier extension. A quoted constructor with that spelling
remains a distinct application. -/
def scalar (x : Atom) : Option (String × String) := do
  let (k,v) ← match x with
    | .grounded (.string s) => some (CarrierKind.builtinString,LiteralHeads.Value.text s)
    | .grounded (.int i) => some (CarrierKind.builtinInt,LiteralHeads.Value.integer i)
    | .grounded (.bool b) => some (CarrierKind.builtinBool,LiteralHeads.Value.boolean b)
    | _ => none
  let types := T.source.parts.flatMap fun
    | .objects (.types ss) => ss
    | _ => []
  let [carrier] := (types.filter (·.carrier == k) |>.map (·.name)).eraseDups | none
  return (carrier,"^" ++ v.code)

/-- The order on universe variables is declared separately from
constructor order. Resolve a displayed name using the selected family
results, never by accepting a private ordinal from the caller. -/
def universeLevel (name : String) : Option Nat :=
  T.source.parts.findSome? fun
    | .objects (.operations ops) => ops.findSome? fun op =>
      match op.result with
      | .name marker => ConstructorNames.universeOrdinal? name marker
      | _ => none
    | _ => none

def sortName (name : String) : Option (Term 0) := do
  guard (ConstructorNames.universe? name).isNone
  if let some a := types T.entry name then return a
  if name == "Sort" then return ← types T.entry "Type"
  return .head (.sort (.param (← universeLevel T name)))

/-- The order on printed constructor trees compares names and integer
values before applications. A bag uses this canonical order regardless of the order
in which the caller wrote its members. -/
def wireKind : Atom → Nat
  | .symbol _ => 0
  | .grounded (.int _) => 1
  | .grounded (.string _) => 2
  | .expression _ => 5
  | _ => 6

/-- Compare the keys that a member request sees at its own scope.
A surrounding name has already been opened. A lambda belonging to the
member still binds by index. Its spelling cannot affect the position. -/
inductive Wire where
  | opened (level : Nat)
  | literal (value : Atom)
  | form (items : List Wire)
  | binding (tag : Int)

def Wire.kind : Wire → Nat
  | .opened _ => 0
  | .literal v => wireKind v + 1
  | .form _ => 6
  | .binding _ => 7

def Wire.reference (width localDepth i : Nat) : Wire :=
  if i < localDepth then .form [.binding (-2),.literal (.grounded (.int i))]
  else .opened (width - 1 - i)

def wire (names : List (Option String)) (localDepth : Nat) : Atom → Wire
  | a@(.symbol x) => Id.run do
    if x.startsWith "^" then
      if let some i := (x.drop 1).toString.toNat? then
        return Wire.reference names.length localDepth i
    if let some i := names.idxOf? (some x) then
      return Wire.reference names.length localDepth i
    return .literal a
  | .expression [.symbol tag,body] =>
    match binder tag with
    | .ok name => .form [.binding (-1),wire (name :: names) (localDepth+1) body]
    | .error _ => .form [.literal (.symbol tag),wire names localDepth body]
  | .expression xs => .form (xs.map (wire names localDepth))
  | a => .literal a

mutual
def wireOrder : Wire → Wire → Ordering
  | .opened x,.opened y => compare x y
  | .binding x,.binding y => compare x y
  | .literal (.grounded (.string x)),.literal (.grounded (.string y)) => compare x y
  | .literal (.grounded (.int x)),.literal (.grounded (.int y)) => compare x y
  | .literal (.symbol x),.literal (.symbol y) => compare x y
  | .form xs,.form ys => wireFields xs ys
  | x,y => compare x.kind y.kind
termination_by structural x _ => x

def wireFields : List Wire → List Wire → Ordering
  | [],[] => .eq
  | [],_ :: _ => .lt
  | _ :: _,[] => .gt
  | x::xs,y::ys => match wireOrder x y with
    | .eq => wireFields xs ys
    | c => c
termination_by structural xs _ => xs
end

/-- Order by the original terms, never by newly allocated parameter
slots. Stable sorting preserves all repeated occurrences. -/
def sortedMembers (names : List (Option String)) (before after : List Atom) : List Atom :=
  (((before.map (wire names 0)).zip after).mergeSort fun x y => wireOrder x.1 y.1 != .gt).map Prod.snd

theorem sorted_perm (names : List (Option String)) {before after : List Atom}
    (h : before.length = after.length) : (sortedMembers names before after).Perm after := by
  let keys := before.map (wire names 0)
  have size : keys.length = after.length := by simp [keys,h]
  have p := List.mergeSort_perm (keys.zip after) (fun x y => wireOrder x.1 y.1 != .gt)
  have untouched : (keys.zip after).map Prod.snd = after := List.map_snd_zip (by omega)
  have q := p.map Prod.snd
  rw [untouched] at q
  exact q

def orderedWire (names : List (Option String)) (before after : List Atom) : List Atom := Id.run do
  let h :: xs := before | return after
  let g :: ys := after | return after
  unless xs.length == ys.length && xs.length > 1 do return after
  let k ← match h with
    | .grounded (.string raw) => pure ((carrier T (Pattern.literalHead raw)).map Prod.fst)
    | .expression [.symbol name,_] => pure (kind name).toOption
    | _ => pure none
  if k == some .hashSet || k == some .hashBag then return g :: sortedMembers names xs ys
  return after

abbrev Member (n : Nat) := Pattern × Term n

/-- Only sets contract equal interpreted terms. Binder spellings are
irrelevant to the comparison. -/
def membersAt {n : Nat} (kind : CollType) (xs : List (Member n)) : List (Member n) :=
  if kind == .hashSet then
    (xs.foldl (fun (seen : List (Member n)) v =>
      if seen.any (fun w => decide (w.2 = v.2)) then seen else v :: seen) []).reverse
  else xs

theorem bag_positions {n : Nat} (xs : List (Member n)) :
    membersAt .hashBag xs = xs := by simp [membersAt]

/- Keep the named source pattern as well as its interpretation at the
actual depth. An index is local to this scope. A named binder shadows
a binder with the same spelling. -/
mutual
def value (n : Nat) (names : List (Option String)) : Atom → Decode (Pattern × Term n)
  | .symbol x => boundName n names x
  | x@(.grounded _) => do
    let some (_,tag) := scalar T x | throw "no unique carrier for the displayed literal"
    let some j := names.reverse.findIdx? (· == some tag) | throw "literal outside the parameter context"
    boundName n names s!"^{names.length - 1 - j}"
  | .expression [.expression [.symbol "Free",sort],word] => do
    let some label := nominal T sort word | throw "unregistered literal name"
    let some t := readHead T.entry (n := n) label [] | throw "invalid literal sort"
    return (.apply label [], t)
  | .expression (.grounded (.string raw) :: args) => do
    -- Displayed strings denote authored heads, just as at a declaration.
    let label := Pattern.literalHead raw
    let fields ← values n names args
    let shapes := fields.map fun x => IndCompiler.Contextual.Blocks.width x.1
    if shapes.any Option.isSome then
      let code := IndCompiler.Contextual.Blocks.code label shapes
      if (constructor T.entry code).isSome then
        let some t := readHead T.entry code (fields.map Prod.snd)
          | throw "wrong operand count in a block application"
        let ps := (shapes.zip (fields.map Prod.fst)).map IndCompiler.Contextual.Blocks.openEmpty
        return (.apply code ps,t)
    if let some (k,ty) := carrier T label then
      if let [(p,w)] := fields then
        if let some (j,a,_) := ConstructorNames.unfoldCollLit w then
          if k == j && a == liftClosed ty then
            let some v := readHead T.entry label [w] | throw "ill-formed collection argument"
            return (.apply label [p],v)
      let fields := membersAt k fields
      let xs := ConstructorNames.collLit k (liftClosed ty) (fields.map Prod.snd)
      let some v := readHead T.entry label [xs]
        | throw s!"invalid collection application {label}"
      return (.apply label [.collection k (fields.map Prod.fst) none],v)
    let some v := readHead T.entry label (fields.map Prod.snd)
      | throw s!"invalid constructor application {label}"
    return (.apply label (fields.map Prod.fst),v)
  | .expression (.expression [.symbol label,elem] :: args) => do
    let k ← kind label
    let a ← typeOf n names elem
    let fields := membersAt k (← values n names args)
    return (.collection k (fields.map Prod.fst) none,ConstructorNames.collLit k a (fields.map Prod.snd))
  | .expression [.symbol "@bind",count,x] => do
    let (p,v) ← value n names x
    return (← group (← natural count) p,v)
  | .expression (.symbol "@apply" :: head :: args) => do
    let (p,v) ← value n names head
    let fields ← values n names args
    return (.apply Pattern.evalHead (p :: fields.map Prod.fst), (fields.map Prod.snd).foldl Tm.app v)
  | .expression [.symbol s,body] => do
    let hint ← binder s
    let (p,v) ← value (n+1) (hint :: names) body
    return (.lambda hint p,.lam v)
  | _ => throw "expected an object in the displayed scope"
termination_by structural t => t

def values (n : Nat) (names : List (Option String)) : List Atom → Decode (List (Pattern × Term n))
  | [] => return []
  | x :: xs => return (← value n names x) :: (← values n names xs)
termination_by structural ts => ts

def typeOf (n : Nat) (names : List (Option String)) : Atom → Decode (Term n)
  | .grounded (.string name) => do
    let some a := sortName T name | throw s!"unknown sort {name}"
    return liftClosed a
  | .symbol x => do
    let (_,a) ← boundName n names x
    return a
  | .expression [.symbol "Arrow",a,b] => do
    return .pi (← typeOf n names a) (rename wk (← typeOf n names b))
  | .expression [.symbol "Pi",a,.expression [.symbol x,b]] => do
    return .pi (← typeOf n names a) (← typeOf (n+1) ((← binder x) :: names) b)
  | .expression [.symbol k,a] => return ConstructorNames.collTy (← kind k) (← typeOf n names a)
  | .expression (.grounded (.string label) :: args) => do
    let some head := sortName T label | throw s!"unknown sort family {label}"
    let fields ← values n names args
    return (fields.map Prod.snd).foldl Tm.app (liftClosed head)
  | _ => throw "expected a sort in the displayed scope"
termination_by structural a => a
end

def ends (n : Nat) (names : List (Option String)) : Atom → Decode (Term n × Term n)
  | .expression [.symbol "sorts",a,b] => return (← typeOf T n names a,← typeOf T n names b)
  | a => do
    let t ← typeOf T n names a
    return (t,t)

/-- An authored variadic domain is instantiated by the block carried
by this operand. Check both endpoints even for a single written sort. -/
def specialize : Atom → Atom → Decode Atom
  | .expression [.symbol "Pi",a,.expression [.symbol name,b]],.expression [.symbol _,v] => do
    return .expression [.symbol "Pi",a,.expression [.symbol name,← specialize b v]]
  | .expression [.symbol "Arrow",.expression [.symbol "Multi",a],b],
      .expression [.symbol "@bind",width,body] => do
    let size ← natural width
    let mut t := body
    for _ in [:size] do
      let .expression [.symbol tag,v] := t | throw "too few binders at the displayed width"
      let _ ← binder tag
      t := v
    let out ← specialize b t
    return (List.replicate size a).foldr (fun x y => .expression [.symbol "Arrow",x,y]) out
  | .expression [.symbol "Arrow",a,b],.expression [.symbol _,v] => do
    return .expression [.symbol "Arrow",a,← specialize b v]
  | t,_ => pure t
termination_by structural s _ => s

def endsAt (n : Nat) (names : List (Option String)) (sorts x y : Atom) :
    Decode (Term n × Term n) := do
  match sorts with
  | .expression [.symbol "sorts",a,b] =>
    return (← typeOf T n names (← specialize a x),← typeOf T n names (← specialize b y))
  | a =>
    let t ← typeOf T n names (← specialize a x)
    unless t = (← typeOf T n names (← specialize a y)) do throw "the block widths differ"
    return (t,t)

def endpoint {n : Nat} (Γ : Context n) (names : List (Option String)) (a : Term n) (v : Atom) :
    Decode (Pattern × Motion.Endpoint n) := do
  let (p,x) ← value T n names v
  let some formed := Objects.admitWith T.entry Γ p a
      (fun qs => ApplicationFormation.issue T.entry (Motion.allowanceFor T.entry qs) qs)
    | throw "ill-typed displayed endpoint"
  unless formed.value = x do throw "displayed annotation disagrees with its receiving telescope"
  return (p,⟨a,x⟩)

open Motion.Consequences (Fact)

def form (q : Query T) : Decode (Fact T) := do
  match ok : ApplicationFormation.issue T.entry (Motion.allowanceFor T.entry q.requirements) q.requirements with
  | none => throw "ill-formed local call"
  | some _ => return ⟨q,ApplicationFormation.issued _ ok⟩

end Mettapedia.GSLT.Compilation.Correctness.SourceOperands
