module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclarationBinding

/-!
# Origins and scope for declarations carried by module instances

An introduction is indexed by the instance and its position in that
instance. Joining a shared dependency twice therefore retains its
declarations once. Changing the syntax of one branch affects exactly
the declarations carried by that branch.

Sort exports and constructor substitutions use the same object actions
as the ordinary module evaluator. A declaration records its original
owner, original expression, visible nullary and collection constructors
and current reading.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Owned

open LbnfDecode (Decode)
open ModuleAlgebra (Entry)

/-- An additional family of declarations with an action of signature
interpretations. -/
class Action (A : Type) where
  resolve : List String → A → A
  occurrences : A → ConstructorOccurrences.Uses
  onChange : Change → A → A
  unchanged : ∀ a, onChange .identity a = a
  successive : ∀ f g a, onChange (f.thenDo g) a = onChange g (onChange f a)

instance : Action Judgments.Blocks :=
  ⟨Lexical.statements,Lexical.occurrences,Change.statements,Change.identity_action,Change.composition⟩

variable {A : Type} [Action A]

structure Record (A : Type) [Action A] where
  owner : String
  visible : List String
  carriers : List Origin
  written : A
  current : A
  carried : ∃ f, Action.onChange f (Action.resolve visible written) = current
  deriving DecidableEq

def Record.original (r : Record A) := Action.resolve r.visible r.written

def Record.create (owner : String) (visible : List String) (carriers : List Origin) (a : A) : Record A :=
  ⟨owner,visible,carriers,a,Action.resolve visible a,.identity,Action.unchanged _⟩

def Record.act (f : Change) (r : Record A) : Record A :=
  ⟨r.owner,r.visible,r.carriers,r.written,Action.onChange f r.current,by
    obtain ⟨g,changed⟩ := r.carried
    exact ⟨g.thenDo f,by rw [Action.successive,changed]⟩⟩

theorem Record.act_after (f g : Change) (r : Record A) :
    (r.act f).act g = r.act (f.thenDo g) := by
  simp [Record.act,Action.successive]

theorem scope (r : Record Judgments.Blocks) :
    r.current.inferences.map (fun i => (i.name,i.context.map Prod.fst,i.premises.map Change.scope)) =
      r.original.inferences.map (fun i => (i.name,i.context.map Prod.fst,i.premises.map Change.scope)) := by
  obtain ⟨f,acting⟩ := r.carried
  change f.statements r.original = _ at acting
  rw [← acting]
  change ((r.original.inferences.map f.inference).map _) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact Prod.ext rfl (Prod.ext (f.positions i).1 (f.positions i).2.1)

abbrev Key := Nat × Nat
abbrev Item (A : Type) [Action A] := Entry Key Key (Record A)

structure Family (A : Type) [Action A] where
  objects : Value
  items : List (Item A) := []

def Family.empty : Family A := {objects := {entries := []}}

def Family.contents (s : Family A) : List A := s.items.map (·.body.current)

def Family.move (s : Family A) (new : Value) (f : Change) : Family A :=
  ⟨new,s.items.map fun i => {i with body := i.body.act f}⟩

theorem Family.addresses (s : Family A) (new : Value) (f : Change) :
    (s.move new f).items.map (fun i => (i.origin,i.body.owner,i.body.original)) =
      s.items.map (fun i => (i.origin,i.body.owner,i.body.original)) := by
  simp [move,Record.act,Record.original,List.map_map,Function.comp_def]

theorem Family.effects (s : Family A) (new : Value) (f : Change) :
    (s.move new f).contents = s.contents.map (Action.onChange f) := by
  simp [move,contents,Record.act,List.map_map,Function.comp_def]

def Family.join [DecidableEq A] (s t : Family A) : Decode (Family A) := do
  let result ← (joinValues s.objects t.objects).mapError reprStr
  let some chosen := ModuleAlgebra.orderedJoin? s.items t.items
    | throw "two branches interpret the same declaration incompatibly"
  return ⟨result,chosen⟩

theorem Family.joined [DecidableEq A] {s t result : Family A} (ok : s.join t = .ok result) (x : Item A) :
    x ∈ result.items ↔ x ∈ s.items ∨ x ∈ t.items := by
  unfold join at ok
  cases h : (joinValues s.objects t.objects).mapError reprStr with
  | error msg => rw [h] at ok; contradiction
  | ok output =>
    simp only [h,bind,Except.bind] at ok
    split at ok
    · rename_i items issued
      cases ok
      have membership := ModuleAlgebra.orderedCheck_toFinset (s.items ++ t.items) items issued
      have same := Finset.ext_iff.mp membership x
      simpa using same
    · contradiction

/-- A proof block is attached after the indicated number of syntax
blocks in its theory. The list order also distinguishes consecutive
proof blocks at the same place. -/
structure Placement (A : Type) where
  after : Nat
  declaration : A

def introduced (inst : Nat) (owner : String) (visible : List String) (carriers : List Origin)
    (declarations : List (Placement A)) (k : Nat) :
    List (Item A) :=
  declarations.zipIdx.filterMap fun (p,i) =>
    if p.after == k then some ⟨(inst,i),(inst,i),.create owner visible carriers p.declaration⟩ else none

theorem introduced_iff (inst k : Nat) (owner : String) (visible : List String) (carriers : List Origin)
    (declarations : List (Placement A)) (x : Item A) :
    x ∈ introduced inst owner visible carriers declarations k ↔
      ∃ p i, (p,i) ∈ declarations.zipIdx ∧ p.after = k ∧
        x = ⟨(inst,i),(inst,i),.create owner visible carriers p.declaration⟩ := by
  constructor
  · intro mem
    obtain ⟨⟨p,i⟩,atIndex,placed⟩ := List.mem_filterMap.mp mem
    dsimp only at placed
    split at placed
    · rename_i here
      exact ⟨p,i,atIndex,beq_iff_eq.mp here,(Option.some.inj placed).symm⟩
    · contradiction
  · rintro ⟨p,i,mem,rfl,rfl⟩
    exact List.mem_filterMap.mpr ⟨(p,i),mem,by simp⟩

/-- Judgment arguments have declared sorts. Resolve the implicit
operations of those sorts in the signature at the block boundary. -/
def typedCarriers (v : Value) : List Origin :=
  let cs := Lexical.Collections.carriers v
  if cs.isEmpty then [] else v.entries.filterMap fun i => match i.body with
    | .term _ =>
      if cs.any (fun c => c.id == i.origin && Lexical.Collections.visible cs i.body c)
      then some i.origin else none
    | _ => none

def Family.attach (s : Family A) (inst : Nat) (owner : String)
    (declarations : List (Placement A)) (k : Nat) : Family A :=
  let items := introduced inst owner (nullaries s.objects) (typedCarriers s.objects) declarations k
  {s with items := s.items ++ items}

def Family.publish (inst : Nat) (s : Family A) (e : Export) : Decode (Family A) := do
  let result ← (elaborateExport inst s.objects e).mapError reprStr
  match e.renamed with
  | none => return {s with objects := result}
  | some target => return s.move result (.exportSort e.sort target)

def Family.substitute (s : Family A) (e : Replacement) : Decode (Family A) := do
  let some item := s.objects.entries.find? (·.label == (.term,e.old))
    | throw s!"missing original constructor {e.old}"
  let .term old := item.body | throw "the replacement does not name a constructor"
  let some plan := SignatureInterpretation.buildReplacementPlan old e.rule
    | throw s!"no replacement plan for {e.old}"
  let uses := s.contents.flatMap Action.occurrences
  if let some actual := ConstructorOccurrences.mismatch e.old old.params.length uses then
    throw (reprStr (Error.arity e.old old.params.length actual))
  let result ← (elaborateReplacement s.objects e).mapError reprStr
  return s.move result (.replaceTerm plan)

theorem Family.checked_argument_count {s t : Family A} {e : Replacement} {item : Mettapedia.GSLT.LanguageDef.ModuleSource.Item}
    {old : Mettapedia.OSLF.MeTTaIL.Syntax.GrammarRule}
    (found : s.objects.entries.find? (·.label == (.term,e.old)) = some item)
    (original : item.body = .term old) (ok : s.substitute e = .ok t) :
    ∀ k, (e.old,k) ∈ s.contents.flatMap Action.occurrences → k = old.params.length := by
  apply (ConstructorOccurrences.mismatch_iff ..).mp
  cases checked : ConstructorOccurrences.mismatch e.old old.params.length (s.contents.flatMap Action.occurrences) with
  | none => rfl
  | some actual =>
    cases h : SignatureInterpretation.buildReplacementPlan old e.rule <;>
      simp [Family.substitute,found,original,h,checked,bind,Except.bind,Except.mapError] at ok

def Family.act (inst : Nat) (s : Family A) : Block → Decode (Family A)
  | .exports items => items.foldlM (Family.publish inst) s
  | .replacements items => items.foldlM Family.substitute s
  | block => do
    let value ← (applyBlock inst s.objects block).mapError reprStr
    return {s with objects := value}

def Family.extend (s : Family A) (inst : Nat) (owner : String)
    (declarations : List (Placement A)) (objects : List Block) : Decode (Family A) := do
  unless declarations.all (fun d => decide (d.after ≤ objects.length)) do
    throw s!"a declaration of {owner} is outside its theory"
  let mut result := s.attach inst owner declarations 0
  for (block,i) in objects.zipIdx do
    result := (← result.act inst block).attach inst owner declarations (i+1)
  return result

end Mettapedia.GSLT.LanguageDef.ModuleSource.Owned
