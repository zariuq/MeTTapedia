import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseRules
import Mettapedia.GSLT.Compilation.EvaluationQualifiedValueRoot
import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfTree

/-! # Reading the closed-step service exported with a native CEK table

The service is part of the executable. Its set store, synchronous schedule,
constructor gates, original premise joins and guarded-return links are
checked together. Row names are local; no reordering may add or remove a
physical rule. The CEK rows themselves round-trip with their premises.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Wire
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open EvaluationStructuralValues (NativeTable.Table)
open Physical (Header Op)
open LanguageDef.ModuleSource.LbnfDecode (items)
open private str list scalar pattern patterns patternWire patternsWire localType tyWire from Mettapedia.GSLT.Compilation.EvaluationNativeRuleTable

private def sym := Atom.symbol
private def form (s : String) (xs : List Atom) := Atom.expression (sym s :: xs)

private def premise : Atom → Except String Premise
  | .expression [.symbol "step",s,t] => return .congruence (← pattern s) (← pattern t)
  | .expression [.symbol "query",rel,args] => return .relationQuery (← scalar rel) (← patterns args)
  | _ => throw "expected a constructor child step or a relation query"
private def premiseWire : Premise → Option Atom
  | .congruence s t => return form "step" [←patternWire s,←patternWire t]
  | .relationQuery rel args => return form "query" [str rel,←patternsWire args]
  | _ => none

private def row : Atom → Except String RewriteRule
  | .expression [.symbol "rewrite",n,ctx,ps,left,right,.symbol "none"] => return {
      name := ← scalar n, typeContext := ← (← items ctx).mapM localType,
      premises := ← (← items ps).mapM premise, left := ← pattern left, right := ← pattern right }
  | _ => throw "expected a constructor rewrite with implicit captures"
private def rowWire (r : RewriteRule) : Option Atom := do
  guard r.bindings.isNone
  let ctx ← r.typeContext.mapM fun (x,t) => do return .expression [str x,← tyWire t]
  return form "rewrite" [str r.name,list ctx,list (←r.premises.mapM premiseWire),←patternWire r.left,←patternWire r.right,sym "none"]

structure NativeRule where
  name : String
  body : Atom
  deriving DecidableEq

private def nativeRule : Atom → Except String NativeRule
  | .expression [.symbol "tcrule",.symbol n,body] => return ⟨n,body⟩
  | _ => throw "expected a native Transform rule"

structure Packet where
  table : EvaluationStructuralValues.NativeTable.Table
  guards : List String
  service : List NativeRule

def Packet.wire (c : Packet) : Option Atom := do
  return form "closed-cek" [str c.table.name,sym "LNil",list (← c.table.rows.mapM rowWire),
    form "closed-step-table" [sym "set",sym "every",list (c.guards.map str),
      list (c.service.map fun r => form "tcrule" [sym r.name,r.body])]]

private def parse : Atom → Except String Packet
  | .expression [.symbol "closed-cek",n,.symbol "LNil",rs,
      .expression [.symbol "closed-step-table",.symbol "set",.symbol "every",guards,ts]] => do
    return ⟨⟨← scalar n,← (← items rs).mapM row⟩,← (← items guards).mapM scalar,← (← items ts).mapM nativeRule⟩
  | _ => throw "expected an equation-free CEK packet with a synchronous set-store closed-step service"

def read (a : Atom) : Except String Packet := do
  let packet ← parse a
  unless packet.wire = some a do throw "closed-step packet does not round-trip"
  return packet

theorem read_faithful {a c} (ok : read a = .ok c) : c.wire = some a := by
  cases h : parse a with
  | error why => simp [read,h,bind,Except.bind] at ok
  | ok p =>
    by_cases same : p.wire = some a
    · obtain rfl : p = c := by simpa [read,h,same,bind,Except.bind,pure,Except.pure] using ok
      exact same
    · simp [read,h,same,bind,Except.bind,throw] at ok

def readText (text : String) : Except String Packet := do
  let [a] ← Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource text | throw "expected one CEK packet"
  read a

private def cell (values : List Atom) := values.foldr (fun x xs => form "cell" [x,xs]) (sym "nil")

mutual
private def term (reg_ : String → Atom) : Pattern → Option Atom
  | .fvar x => some (form "var" [reg_ x])
  | .apply c xs => return form "ap" [str c,cell (← terms reg_ xs)]
  | _ => none
private def terms (reg_ : String → Atom) : List Pattern → Option (List Atom)
  | [] => some []
  | x::xs => return (←term reg_ x) :: (←terms reg_ xs)
end

def relationName (sort : String) := "CekClosedMiss/" ++ sort
def missName (head : String) := head ++ "/cekClosedMiss"
private def query (rel : String) (t : Atom) := form "," [str rel,cell [t]]

private def fact (reg_ : String → Atom) (rel : String) : Fact → Option Atom
  | .ask t => return form "demand" [sym "query",query rel (← term reg_ t)]
  | .need t => return form "cek-raw-need" [← term reg_ t]
  | .ready t => return form "cek-raw-ready" [← term reg_ t]
  | .closed t => return form "cek-raw-closed" [← term reg_ t]
  | .answer t v => return form "cek-raw-answer" [← term reg_ t,← term reg_ v]
  | .hit t => return form "cek-raw-hit" [← term reg_ t]
  | .miss t => do
    let x ← term reg_ t
    return form "answer" [sym "query",query rel x,cell [x]]

def body (op : Op) : Option Atom := do
  let reg_ := match op with
    | .clause _ => str
    | _ => fun s => Atom.grounded (.int (.ofNat (s.toNat?.getD 0)))
  let rel := match op with | .request h | .miss h => relationName h.sort | _ => ""
  let row := op.schema
  let reads ← row.reads.mapM (fact reg_ rel)
  let absent ← row.absent.mapM (fact reg_ rel)
  let writes ← row.makes.mapM (fact reg_ rel)
  return list ([form "read" reads] ++ (if absent.isEmpty then [] else [form "absent" absent]) ++ [form "make" writes])

mutual
private def readTerm : Atom → Except String Pattern
  | .expression [.symbol "var",.grounded (.string x)] => return .fvar x
  | .expression [.symbol "var",.grounded (.int (.ofNat i))] => return .fvar (toString i)
  | .expression [.symbol "ap",.grounded (.string h),xs] => return .apply h (← readCells xs)
  | _ => throw "invalid closed-table object template"
private def readCells : Atom → Except String (List Pattern)
  | .symbol "nil" => return []
  | .expression [.symbol "cell",x,xs] => return (← readTerm x) :: (← readCells xs)
  | _ => throw "invalid closed-table constructor fields"
end

private def readQuery (l : LanguageDef) : Atom → Except String Pattern
  | .expression [.symbol ",",.grounded (.string rel),tuple] => do
    let [t] ← readCells tuple | throw "expected a unary private guard"
    let .apply head _ := t | throw "a guard needs a constructor head"
    let some (s,_) := ConstructorEquality.Wire.signature l head | throw s!"unknown guard head {head}"
    unless rel = relationName s do throw s!"incorrect private relation for {head}"
    return t
  | _ => throw "invalid private guard request"

private def readFact (l : LanguageDef) : Atom → Except String Fact
  | .expression [.symbol "demand",.symbol "query",q] => return .ask (← readQuery l q)
  | .expression [.symbol "answer",.symbol "query",q,tuple] => do
    let t ← readQuery l q
    unless (← readCells tuple) = [t] do throw "a private guard changed its subject"
    return .miss t
  | .expression [.symbol "cek-raw-need",t] => return .need (← readTerm t)
  | .expression [.symbol "cek-raw-ready",t] => return .ready (← readTerm t)
  | .expression [.symbol "cek-raw-closed",t] => return .closed (← readTerm t)
  | .expression [.symbol "cek-raw-hit",t] => return .hit (← readTerm t)
  | .expression [.symbol "cek-raw-answer",t,v] => return .answer (← readTerm t) (← readTerm v)
  | _ => throw "unknown closed-table fact"

def decode (l : LanguageDef) (r : NativeRule) : Except String Physical.Schema := do
  match ← items r.body with
  | [.expression (.symbol "read" :: rs),.expression (.symbol "make" :: ws)] =>
    return ⟨← rs.mapM (readFact l),[],← ws.mapM (readFact l)⟩
  | [.expression (.symbol "read" :: rs),.expression (.symbol "absent" :: neg),.expression (.symbol "make" :: ws)] =>
    return ⟨← rs.mapM (readFact l),← neg.mapM (readFact l),← ws.mapM (readFact l)⟩
  | _ => throw s!"{r.name}: expected reads, an optional absence check, and makes"

/-- Every recognized occurrence has exactly the body of the ground schema
it represents. Multiple rows with the same body remain multiple occurrences. -/
structure Service (p : EvaluationLocalWords.Program) (mode : String) (packet : Packet) where
  program : Program p.presentation
  links : List Header
  selected : links = (Physical.headers p.presentation).filter (fun h =>
    (NativeRootFallback.site p mode h.label).isOk &&
      p.presentation.rewrites.any (fun r => Control.LocalStrategy.candidateAt h.label r && !r.premises.isEmpty))
  named : packet.guards.Perm (links.map fun h => missName h.label)
  bodies : List Atom
  rendered : (Physical.ops program links).mapM body = some bodies
  exactRows : (packet.service.map NativeRule.body).Perm bodies
  physical : List Physical.Schema
  decoded : packet.service.mapM (decode p.presentation) = .ok physical
  inventory : physical.Perm ((Physical.ops program links).map Physical.Op.schema)
  unique : (packet.service.map NativeRule.name).Nodup

def qualify (p : EvaluationLocalWords.Program) (mode theoryName : String) (packet : Packet) :
    Except String (Service p mode packet) := do
  unless theoryName = packet.table.name do throw s!"table for {packet.table.name}, expected {theoryName}"
  let program ← compile p.presentation
  let links := (Physical.headers p.presentation).filter fun h =>
    (NativeRootFallback.site p mode h.label).isOk &&
      p.presentation.rewrites.any (fun r => Control.LocalStrategy.candidateAt h.label r && !r.premises.isEmpty)
  if links.isEmpty then throw "no authored terminal root has a child-step premise"
  let some ⟨bodies,rendered⟩ := ((Physical.ops program links).mapM body).attach | throw "a raw rule has no constructor wire"
  match reading : packet.service.mapM (decode p.presentation) with
  | .error msg => throw msg
  | .ok physical =>
    if ok : packet.guards.Perm (links.map fun h => missName h.label) ∧ (packet.service.map NativeRule.name).Nodup ∧
        (packet.service.map NativeRule.body).Perm bodies ∧ physical.Perm ((Physical.ops program links).map Physical.Op.schema) then
      return ⟨program,links,rfl,ok.1,bodies,rendered,ok.2.2.1,physical,reading,ok.2.2.2,ok.2.1⟩
    else throw "closed-step service changed a guard, a physical clause, or its multiplicity"


private theorem mapM_mem {α β} {f : α → Option β} {xs : List α} {ys : List β}
    (read : xs.mapM f = some ys) (y : β) : y ∈ ys ↔ ∃ x ∈ xs, f x = some y := by
  have paired := Mettapedia.Data.List.option_mapM_forall₂ f xs ys read
  clear read
  induction paired with
  | nil => simp
  | @cons a b xs ys found more ih =>
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact ⟨a,.inl rfl,found⟩
      · obtain ⟨x,m,eq⟩ := ih.mp h; exact ⟨x,.inr m,eq⟩
    · rintro ⟨x,rfl | m,eq⟩
      · exact .inl (Option.some.inj (eq.symm.trans found))
      · exact .inr (ih.mpr ⟨x,m,eq⟩)

theorem Service.reads_all {p mode packet} (s : Service p mode packet) (a : Atom) :
    (∃ r ∈ packet.service, r.body = a) ↔ ∃ op ∈ Physical.ops s.program s.links, body op = some a := by
  rw [←mapM_mem s.rendered,←s.exactRows.mem_iff]
  exact List.mem_map.symm

def execute (clauses : List Physical.Schema) (arrivals : Nat → Pattern → Prop) : Nat → Store
  | 0 => issued arrivals 0
  | n+1 => fun f => execute clauses arrivals n f ∨ issued arrivals (n+1) f ∨
      ∃ r ∈ clauses, r.Fires (execute clauses arrivals n) f

theorem Service.execution {p mode packet} (s : Service p mode packet) (a : Nat → Pattern → Prop)
    (allowed : ∀ n t, a n t → ∃ h ∈ s.links, h.accepts t) (n : Nat) :
    execute s.physical a n = run s.program a n := by
  rw [← Physical.snapshots_eq s.program s.links a allowed]
  induction n with
  | zero => rfl
  | succ n ih =>
    funext f; apply propext
    simp only [execute,Physical.snapshots,ih,Physical.Emits]
    apply or_congr_right
    apply or_congr_right
    constructor
    · rintro ⟨r,m,ok⟩
      obtain ⟨op,inside,rfl⟩ := List.mem_map.mp (s.inventory.mem_iff.mp m)
      exact ⟨op,inside,ok⟩
    · rintro ⟨op,m,ok⟩
      exact ⟨op.schema,s.inventory.mem_iff.mpr (List.mem_map_of_mem m),ok⟩

theorem Service.no_premature_miss {p mode packet} (s : Service p mode packet) (a : Nat → Pattern → Prop)
    (allowed : ∀ n t, a n t → ∃ h ∈ s.links, h.accepts t) (n : Nat) (rel : Engine.RelationEnv) (t : Pattern)
    (miss : execute s.physical a n (.miss t)) : ¬∃ v, Step rel p.presentation t v := by
  rw [s.execution a allowed] at miss
  exact (invariant s.program a n rel).negative _ miss

theorem Service.miss_exact {p mode packet} (s : Service p mode packet) (a : Nat → Pattern → Prop)
    (allowed : ∀ n t, a n t → ∃ h ∈ s.links, h.accepts t) (n : Nat) (rel : Engine.RelationEnv) (t : Pattern) {sort}
    (typed : ConstructorEquality.Object (ConstructorEquality.Wire.signature p.presentation) sort t)
    (asked : execute s.physical a n (.ask t)) :
    execute s.physical a (n + 3 * LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration.sourceHeight t + 2) (.miss t) ↔
      ¬∃ v, Step rel p.presentation t v := by
  rw [s.execution a allowed] at asked ⊢
  exact miss_iff _ _ rel _ typed n asked


end Mettapedia.GSLT.Compilation.ClosedPremises.Wire
