module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseForms

/-!
# Reading terms with the notation of a theory

Chart cells contain alternative sorted readings of the same words.
Constructors use earlier cells for their parts. A single argument with
no terminal is a sort injection. Its closure is computed separately,
so even a cycle of injections leaves the chart finite. Alternatives
remain distinct until the enclosing declaration supplies its sorts.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseWords
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

structure Reading where
  sort : String
  text : String
  head : String := ""
  left : Bool := false
  right : Bool := false
  begins : Words := []
  deriving BEq, Repr

abbrev Chart := Std.HashMap Words (List Reading)
abbrev Types := List (String × String)

def call (label : String) (args : Words) :=
  Printer.stringLiteral (Pattern.displayHead label) ++ "(" ++ Printer.commas args ++ ")"

def Shape.injection (s : Shape) : Option String := do
  let [.field f] := s.places | none
  guard (f.bound.isEmpty && f.separator.isNone)
  return f.sort

def injections (v : Vocabulary) (term : Reading) (target : String) : List Reading := Id.run do
  if target.isEmpty || term.sort == target then return [term]
  if term.begins.contains target then return []
  if term.sort.isEmpty then return [{term with sort := target}]
  let mut result := #[]
  let mut pending := [(term,[term.sort])]
  for _ in v.constructors do
    if pending.isEmpty then break
    let mut next := []
    for (r,seen) in pending do
      for f in v.constructors do
        if f.injection == some r.sort && !seen.contains f.sort then
          let wrapped := {r with text := call f.head [r.text],sort := f.sort}
          if f.sort == target then result := result.push wrapped
          else next := (wrapped, f.sort :: seen) :: next
    pending := next
  return result.toList.eraseDups

def offered (v : Vocabulary) (t : Chart) (words : Words) (sort : String := "") :=
  ((t.getD words []).flatMap fun p => injections v p sort).eraseDups

def product {α β} (choices : α → List β) : List α → List (List β)
  | [] => [[]]
  | x :: xs =>
    let ys := product choices xs
    (choices x).flatMap fun y => ys.map (y :: ·)

def collection (v : Vocabulary) (t : Chart) (s : String) (sep xs : Words) : List String := Id.run do
  let [delimiter] := sep | return []
  let rows := if xs.isEmpty then [] else divide delimiter xs
  let (members,tail) := match rows.getLast? with
    | some ["...",r] => (rows.dropLast,["..." ++ r])
    | _ => (rows,[])
  let sets := product (fun row => (offered v t row s).map Reading.text) members
  return sets.map fun items => "{" ++ Printer.commas (items ++ tail) ++ "}"

/-- A comma can be an object word as well as an argument separator.
Use the declared arity and the sorts on both sides to decide where to
cut, preserving all successful readings. -/
def typedArgs (v : Vocabulary) (t : Chart) : Words → Words → List Words
  | [],xs => if xs.isEmpty then [[]] else []
  | [s],xs => (offered v t xs s).map fun x => [x.text]
  | s :: more,xs => (cuts "," xs).flatMap fun (first,rest) =>
    (offered v t first s).flatMap fun x => (typedArgs v t more rest).map (x.text :: ·)

def one (v : Vocabulary) (t : Chart) (xs : Words) : Option Reading := do
  let [r] := offered v t xs | none
  return r

def partsOf (s : Shape) : List Slot :=
  s.order.filterMap fun k => s.places.findSome? fun
    | .field x => if x.key == k then some x else none
    | _ => none

def listTerms (v : Vocabulary) (t : Chart) (s : Sequence) (xs : Words) : List Reading := Id.run do
  if !(s.left.isPrefixOf xs && s.right.isSuffixOf xs) then return []
  let some cons := v.constructors.find? (·.head == s.cons) | return []
  let some nil := v.constructors.find? (·.head == s.nil) | return []
  let [first,last] := partsOf cons | return []
  let body := ((xs.drop s.left.length).take (xs.length - s.left.length - s.right.length))
  if !(balanced body) then return []
  let ends := injections v {sort := nil.sort,text := call s.nil []} last.sort
  let mut lists := [(body.length,ends.map Reading.text)]
  for i in (List.range body.length).reverse do
    let rest := body.drop i
    let mut values := []
    if let ["...",tail] := rest then
      if name tail then values := [tail]
    else
      for j in [i+1:body.length+1] do
        let more := body.drop j
        let next := if more.isEmpty || more.head? == some "..." then j else j + s.sep.length
        if next != j && (!s.sep.isPrefixOf more || next == body.length) then continue
        let some tails := lists.lookup next | continue
        for item in offered v t ((body.drop i).take (j-i)) first.sort do
          for tail in tails do
            values := call s.cons [item.text,tail] :: values
    lists := (i,values.eraseDups) :: lists
  return ((lists.lookup 0).getD []).map fun text => {text,sort := last.sort}

def exposed : Place → Bool
  | .field _ => true
  | _ => false

def ungrouped (v : Vocabulary) (parent : Shape) (child : Reading) (left right : Bool) : Bool :=
  if child.head.isEmpty then true else
  let before := left && child.right && v.taker child.head parent.head == some .second
  let after := right && child.left && v.taker parent.head child.head == some .first
  !(before || after)

structure Match where
  values : List (String × String) := []
  names : List (String × String) := []

def enter (m : Match) (f : Slot) (text : String) : Match :=
  let written := f.bound.foldr (fun p b => "^" ++ (m.names.lookup p.1).getD "" ++ "." ++ b) text
  {m with values := (f.key,written) :: m.values}

def matchesOf (v : Vocabulary) (t : Chart) (s : Shape) (first : Bool) (m : Match) :
    List Place → Words → List Words
  | [],xs => if xs.isEmpty then (arguments s m.values).toList else []
  | .text a :: rest,x :: xs =>
    if x == a then matchesOf v t s false m rest xs else []
  | .binder k :: rest,x :: xs =>
    if !name x then [] else matchesOf v t s false {m with names := (k,x) :: m.names} rest xs
  | .field f :: rest,xs => Id.run do
    let mut out := #[]
    let start := if f.separator.isSome then 0 else 1
    let stop := if rest.isEmpty then xs.length else xs.length - 1
    for i in [start:stop+1] do
      if rest.isEmpty && i != xs.length then continue
      let part := xs.take i
      let more := xs.drop i
      if let .text literal :: _ := rest then
        if more.head? != some literal then continue
      let choices := match f.separator with
        | some sep => collection v t f.sort sep part
        | none =>
          (offered v t part f.sort).filterMap fun (p : Reading) =>
            if rest.isEmpty && p.begins.contains s.sort then none
            else if ungrouped v s p first rest.isEmpty then some p.text else none
      for text in choices do
        out := out ++ (matchesOf v t s false (enter m f text) rest more).toArray
    return out.toList
  | _,_ => []
termination_by structural places _ => places

def literalValue (v : Vocabulary) (xs : Words) :=
  v.constructors.any fun c => c.order.isEmpty && c.places == xs.map Place.text

/-- A complete literal competes with the bare name at any sort.
An explicit binding shadows it. `not` introduces a negative call. -/
def keyword (v : Vocabulary) (x : String) :=
  x == "not" || literalValue v [x]

/-- The sorts for which a word starts a constructor, including through
a leading field. A bare prefix at such a port is missing its operand.
Other ports and words inside a longer notation still admit a name.
Each round that changes the set adds a constructor's result sort. -/
def beginnings (v : Vocabulary) (word : String) : Words := Id.run do
  let mut sorts := v.constructors.filterMap fun c =>
    if c.places.head? == some (.text word) then some c.sort else none
  if sorts.isEmpty then return []
  for _ in v.constructors do
    let before := sorts.length
    for c in v.constructors do
      let .field f :: _ := c.places | continue
      if sorts.contains f.sort && !sorts.contains c.sort then sorts := c.sort :: sorts
    if sorts.length == before then break
  return sorts.eraseDups

def cell (v : Vocabulary) (known : Types) (t : Chart) (xs : Words) : List Reading := Id.run do
  if xs.isEmpty || !balanced xs then return []
  let mut rows : Array Reading := #[]
  let variableName := match xs with
    | [a] => if name a then some a else none
    | _ => none
  let bound := variableName.bind fun x => known.lookup x
  if let some x := variableName then
    if bound.isSome || !keyword v x then
      let begins := if bound.isSome || x.startsWith "«" then [] else beginnings v x
      rows := rows.push {sort := bound.getD "", text := localName x,begins}
  if let some inner := inside "(" xs then
    for (left,right) in cuts "~>" inner do
      for op in v.constructors do
        if op.head != "~>" then continue
        let [a,b] := partsOf op | continue
        for x in offered v t left a.sort do
          for y in offered v t right b.sort do
            rows := rows.push {sort := op.sort,text := call op.head [x.text,y.text]}
    let writesList := v.sequences.any fun s => s.left == ["("] && s.right == [")"]
    if !writesList || inner.length > 1 then
      for p in t.getD inner [] do rows := rows.push {sort := p.sort,text := p.text}
  if let "?" :: x :: args := xs then
    if let some inner := inside "[" args then
      let fields := if inner.isEmpty then [] else divide "," inner
      for values in product (fun row => (offered v t row).map Reading.text) fields do
        rows := rows.push {sort := (known.lookup x).getD "",text := "?" ++ x ++ "[" ++ Printer.commas values ++ "]"}
  if let head :: args := xs then
    if let some inner := inside "(" args then
      for op in v.constructors do
        if head == Printer.stringLiteral (Pattern.displayHead op.head) then
          for args in typedArgs v t ((partsOf op).map Slot.sort) inner do
            rows := rows.push {sort := op.sort,text := call op.head args}
  -- Keep a complete literal such as `&self` intact when its first
  -- word can also introduce a constructor with an operand.
  let literal := literalValue v xs
  for op in v.constructors do
    if op.injection.isSome || (bound.isSome && op.order.isEmpty) then continue
    if literal && !op.order.isEmpty then continue
    if op.places.any (fun | .text w => !xs.contains w | _ => false) then continue
    for args in matchesOf v t op true {} op.places xs do
      rows := rows.push {
        sort := op.sort, text := call op.head args, head := op.head
        left := op.places.head?.any exposed, right := op.places.getLast?.any exposed}
  if !literal then
    for sequence in v.sequences do
      rows := rows ++ (listTerms v t sequence xs).toArray
  return rows.toList.eraseDups

/-- Each row depends only on shorter intervals. No search depth is
chosen by the caller. Injections are inserted only at a typed port. -/
def chart (v : Vocabulary) (known : Types) (input : Words) : Chart := Id.run do
  let mut t : Chart := {}
  for n in [1:input.length+1] do
    for i in [0:input.length+1-n] do
      let part := (input.drop i).take n
      if !t.contains part then t := t.insert part (cell v known t part)
  return t

end Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseWords
