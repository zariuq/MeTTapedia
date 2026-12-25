module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementSources
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementTyping
public import Mettapedia.Validation.GSLT.VerifiedFields
public import Mettapedia.GSLT.Compilation.Correctness.StructuralComputation

/-!
# Recover omitted parameters at the declared telescope

Read clues from the typed conclusion and the actual parents in order.
A formal applied to distinct local variables determines a lambda over
just those variables. Reject a projection if the value needs another
local variable. Outer rigid arguments keep their identities. This
procedure proposes substitutions. A site is only accepted after the
line checker has read the substituted rule and every child.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ReceiptAssignment

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments
open Mettapedia.GSLT.LanguageDef.ModuleSource
variable {n m k : Nat} {ds : Signature}

abbrev Map (n m : Nat) := Fin n → Option (Fin m)

def lift (f : Map n m) : Map (n+1) (m+1) :=
  Fin.cases (some 0) fun i => (f i).map Fin.succ

def project {n m : Nat} (f : Map n m) : Term n → Option (Term m)
  | .var i => Tm.var <$> f i
  | .head x => some (.head x)
  | .const c => some (.const c)
  | .pi a b => return .pi (← project f a) (← project (lift f) b)
  | .sigma a b => return .sigma (← project f a) (← project (lift f) b)
  | .id a b c => return .id (← project f a) (← project f b) (← project f c)
  | .lam t => return .lam (← project (lift f) t)
  | .app a b => return .app (← project f a) (← project f b)
  | .pair a b => return .pair (← project f a) (← project f b)
  | .fst a => return .fst (← project f a)
  | .snd a => return .snd (← project f a)
  | .refl a => return .refl (← project f a)

def close (n : Nat) : (l : Nat) → Term (n+l) → Term n
  | 0,t => t
  | j+1,t => close n j (.lam t)

def inverse (n depth : Nat) (args : List Nat) (v : Term m) : Option (Term n) := do
  guard args.Nodup
  let f : Map m (n+args.length) := fun i => do
    let j ← if i.val < depth then args.idxOf? i.val else some (args.length + (i.val-depth))
    if lt : j < n+args.length then return ⟨j,lt⟩ else none
  return close n args.length (← project f v)

/-- Arguments in a spine are visited from the innermost binder out. -/
def formal (depth : Nat) : Term k → Option (Nat × List Nat)
  | .var i => if i.val ≥ depth then some (i.val-depth,[]) else none
  | .app f (.var i) => do
    guard (i.val < depth)
    let (j,rest) ← formal depth f
    return (j,i.val :: rest)
  | _ => none

abbrev Clues (n : Nat) := List (Nat × Term n)

/-- An application of a formal to an unknown argument can reduce to
a different head. The head of the result is then not an assignment for
the formal. A pattern occurrence in another premise takes priority. -/
def flexible (depth : Nat) : Term k → Bool
  | .var i => decide (depth ≤ i.val)
  | .app f _ => flexible depth f
  | .lam _ => true
  | _ => false

def extract {k m : Nat} (guess : Bool) (n depth : Nat) (x : Term k) (v : Term m) : Clues n :=
  match formal depth x with
  | some (j,args) => ((inverse n depth args v).map (j,·)).toList
  | none => match x,v with
    | .app f a,.app g b =>
      if !guess && flexible depth f then []
      else extract guess n depth f g ++ extract guess n depth a b
    | .pair f a,.pair g b => extract guess n depth f g ++ extract guess n depth a b
    | .lam a,.lam b => extract guess n (depth+1) a b
    | .pi a u,.pi b v | .sigma a u,.sigma b v => extract guess n depth a b ++ extract guess n (depth+1) u v
    | .fst a,.fst b | .snd a,.snd b | .refl a,.refl b => extract guess n depth a b
    | .id a x y,.id b u v => extract guess n depth a b ++ extract guess n depth x u ++ extract guess n depth y v
    | _,_ => []
termination_by structural x

def observe (guess : Bool) (n depth : Nat) (schema : Motion.Goal ds k) (q : Motion.Goal ds m) : Clues n :=
  match schema,q with
  | .judgment c,.judgment d =>
    if c.index == d.index then
      ((forward c.values).zip (forward d.values)).flatMap fun (x,y) => extract guess n depth x y
    else []
  | .step x y,.step u v | .path x y,.path u v | .absent x y,.absent u v =>
    extract guess n depth x.value u.value ++ extract guess n depth y.value v.value ++
      extract guess n depth x.type u.type ++ extract guess n depth y.type v.type
  | .equation a x y,.equation b u v | .apart a x y,.apart b u v =>
    extract guess n depth x u ++ extract guess n depth y v ++ extract guess n depth a b
  | _,_ => []

def assignment (size : Nat) (hints : Clues n) : Option (List (Term n)) :=
  (List.range size).reverse.mapM (fun j => hints.lookup j)

def inputs (r : Motion.Scheme ds) (q : Motion.Goal ds n)
    (parents : List (Motion.Sequent ds)) : Clues n :=
  let written := (r.premises ids r.telescope []).children.filter fun s =>
    match s.goal with | .apart .. => false | _ => true
  let collect := fun guess => observe guess n 0 r.conclusion q ++
    (written.zip parents).flatMap fun (a,b) => observe guess n (a.depth-r.size) a.goal b.goal
  let known := collect false
  if (assignment r.size known).isSome then known else known ++ collect true

/-- An annotation may quantify a variable absent from the conclusion
and from every premise. An object already used at another slot can
also inhabit this slot. The receiving telescope checks that choice. -/
def assignments (size : Nat) (hints : Clues n) : List (List (Term n)) :=
  match assignment size hints with
  | some xs => [xs]
  | none =>
    let seen := (hints.map Prod.snd).eraseDups
    seen.map fun v => (List.range size).reverse.map fun i => (hints.lookup i).getD v

/-- The names that the observed ends of a rule supply. The result of a step
supplies nothing, because the step stands for every value of its names. -/
def observed (row : MovementTelescopes.Movement) :=
  ModuleGrammar.Movements.names row.left ++
    (if row.producesEquation then ModuleGrammar.Movements.names row.right else [])

/-- A parameter that neither an observed end nor a premise supplies is still
quantified. If the result of a step names it, the receipt cites its value.
Otherwise the call has already supplied a value of that sort, a declared
constant supplies it, or the receipt must name a witness. -/
def supplied (row : MovementTelescopes.Movement) :=
  observed row ++ row.premises.flatMap ModuleGrammar.Movements.inPremise

def hasOmissions (row : MovementTelescopes.Movement) : Bool :=
  row.context.any fun p => !(supplied row).contains p.1

def constantAt (T : Motion.Theory) (sort : String) : Option (Term n) := do
  let c ← T.source.parts.findSome? fun
    | .objects (.terms fs _ _) => fs.find? fun op =>
      op.params.isEmpty && op.category == sort && (Motion.nominalName? op.label).isNone
    | _ => none
  readHead T.entry c.label []

/-- Ordinary arguments have indices in reverse telescope order. Residual
inhabitants occur in declaration order. Never guess a value at a slot
whose identity the rule made observable. -/
def complete (T : Motion.Theory) (row : MovementTelescopes.Movement) (hints : Clues n)
    (witnesses : List (Term n)) : Option (List (Term n)) := do
  let fields := row.context.zipIdx
  let known := fun i => hints.lookup (fields.length - 1 - i)
  -- A reply from a later premise cannot discharge a domain that
  -- needed an explicit witness when the clause was emitted.
  let capturedNames := observed row
  let suppliedNames := supplied row
  let resultNames := ModuleGrammar.Movements.names row.right
  let mut remaining := witnesses
  let mut values := []
  for ((name,ty),i) in fields do
    if suppliedNames.contains name then
      values := (← known i) :: values
    else
      let captured := fields.findSome? fun ((other,t),j) =>
        if t = ty && capturedNames.contains other then known j else none
      let constant : Option (Term n) := match ty with
        | .inl (.base a) => constantAt T a
        | _ => none
      match if resultNames.contains name then none else captured <|> constant with
      | some v => values := v :: values
      | none =>
        let v :: tail := remaining | none
        remaining := tail
        values := v :: values
  guard remaining.isEmpty
  return values.reverse

/-- Formation of a site checks the result along with the telescope and
all premise boundaries. Retain the checked result for the line reader. -/
def prepare (T : Motion.Theory) (i : T.Index) (Γ : Context n)
    (hs : List (Call T.judgments n)) (args : List (Term n))
    (cached : VerifiedFields.Cache T.entry := []) :
    Option { t : Motion.Ticket T // Motion.Typed T (Motion.activate T t.citation).result } := do
  let σ ← vector (T.atIndex i).size args
  let c := Motion.Citation.site i Γ hs σ
  guard (Motion.permitted T c)
  let checks := (Motion.activate T c).obligations.checks
  let values ← VerifiedFields.supply T.entry (Motion.allowance T.entry) cached checks
  let batch : VerifiedFields.Batch T.entry checks := ⟨values⟩
  return ⟨⟨c,batch.evidence⟩,by
    intro q mem
    exact batch.valid q (List.mem_append_left _ (List.mem_append_right _ mem))⟩

def ticket (T : Motion.Theory) (i : T.Index) (Γ : Context n)
    (hs : List (Call T.judgments n)) (args : List (Term n)) : Option (Motion.Ticket T) :=
  (prepare T i Γ hs args).map Subtype.val

end Mettapedia.Validation.GSLT.ReceiptAssignment
