module

public import Mettapedia.GSLT.Control.FocusCounterexamples
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-! # Named fields in a sequential evaluation strategy -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Named
open Mettapedia.OSLF.MeTTaIL.Syntax

def positions (ps : List TermParam) (name : String) : List (Fin ps.length) :=
  (List.finRange ps.length).filter (fun i => (ps.get i).bodyName == name)

def field (head : String) (ps : List TermParam) (name : String) : Except String (Fin ps.length) :=
  match positions ps name with
  | [] => .error s!"unknown field {head}.{name}"
  | [i] =>
    match ps.get i with
    | .simple .. => .ok i
    | _ => .error s!"binding field {head}.{name}"
  | _ => .error s!"ambiguous field {head}.{name}"

/-- An accepted selector names a unique ordinary field in this constructor.
The theorem retains its actual index, field type and the lookup of every competitor. -/
theorem field_sound {head name : String} {ps : List TermParam} {i : Fin ps.length}
    (ok : field head ps name = .ok i) :
    (∃ type, ps.get i = .simple name type) ∧ ∀ j : Fin ps.length, (ps.get j).bodyName = name → j = i := by
  unfold field at ok
  split at ok <;> try contradiction
  rename_i j only
  have named : (ps.get j).bodyName = name := by
    have mem : j ∈ positions ps name := only ▸ List.mem_cons_self
    simpa [positions] using mem
  cases shape : ps.get j <;> rw [shape] at ok <;> try contradiction
  cases ok
  simp only [shape,TermParam.bodyName] at named
  subst name
  refine ⟨⟨_,shape⟩,?_⟩
  intro k points
  have mem : k ∈ positions ps _ := List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using points⟩
  rw [only] at mem
  simpa using mem

theorem field_iff {head name : String} {ps : List TermParam} {i : Fin ps.length} :
    field head ps name = .ok i ↔
      (∃ type, ps.get i = .simple name type) ∧ ∀ j : Fin ps.length, (ps.get j).bodyName = name → j = i := by
  refine ⟨field_sound,?_⟩
  rintro ⟨⟨ty,ordinary⟩,unique⟩
  change ps[i.val] = .simple name ty at ordinary
  have inside : i ∈ positions ps name := by simp [positions,ordinary,TermParam.bodyName]
  have only (k : Fin ps.length) (member : k ∈ positions ps name) : k = i :=
    unique k (by simpa [positions] using member)
  have different : (positions ps name).Nodup := (List.nodup_finRange _).filter _
  cases found : positions ps name with
  | nil => rw [found] at inside; contradiction
  | cons j rest =>
    have headEq := only j (found ▸ List.mem_cons_self)
    subst j
    cases rest with
    | nil => simp [field,found,ordinary]
    | cons k ks =>
      have same := only k (found ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      rw [found,same] at different
      simp at different

/-- Under a presentation reorder preserving the named parameters, a strategy
follows the field to its new address in both directions. -/
theorem field_reindex {head name : String} {ps ts : List TermParam} (e : Fin ps.length ≃ Fin ts.length)
    (fields : ∀ j, ts.get (e j) = ps.get j) (i : Fin ps.length) :
    field head ps name = .ok i ↔ field head ts name = .ok (e i) := by
  rw [field_iff,field_iff,fields]
  apply and_congr_right
  intro _
  constructor
  · intro old k selected
    obtain ⟨j,rfl⟩ := e.surjective k
    exact congrArg e (old j (by rwa [fields] at selected))
  · intro new j selected
    exact e.injective (new (e j) (by rwa [fields]))

def parameters (l : LanguageDef) (head : String) : Except String (List TermParam) :=
  match l.terms.filter (fun g => g.label == head) with
  | [g] => .ok g.params
  | [] => .error s!"unknown constructor {head}"
  | _ => .error s!"ambiguous constructor {head}"

def indices (marks : List Focus.Mark) (m : Focus.Mark) :=
  (List.range marks.length).filter (fun i => decide (marks[i]? = some m))

def inspectedBinder : TermParam × Focus.Mark → Bool
  | (_, .wildcard) | (.simple .., _) => false
  | _ => true

/-- The selected and tested fields must be ordinary parameters. An
uninspected wildcard may retain an open binder of any shape. -/
def site (head : String) (ps : List TermParam) (marks : List Focus.Mark) : Except String Declaration.FieldContext :=
  if marks.length != ps.length then .error s!"wrong context arity for {head}"
  else match (ps.zip marks).find? inspectedBinder with
  | some (p,_) => .error s!"binding field {head}.{p.bodyName}"
  | none => match indices marks .hole with
    | [i] => .ok ⟨i,indices marks .value⟩
    | [] => .error s!"missing hole in {head}"
    | _ => .error s!"multiple holes in {head}"

def atHead {α : Type} (head : String) (rs : List (String × α)) :=
  (rs.filter (fun r => r.1 == head)).map Prod.snd

def focusOrder (l : LanguageDef) (head : String) (contexts : List (List Focus.Mark)) : Except String Order := do
  let ps ← parameters l head
  let rows ← contexts.mapM (site head ps)
  match Focus.classify rows with
  | .sequential order => return ⟨head,order⟩
  | .overlap a b => throw s!"overlapping contexts for {head} with pending fields {a} and {b}"
  | .uncovered settled => throw s!"uncovered context for {head} with settled fields {settled}"

def focusOrders (l : LanguageDef) (rs : List (String × List Focus.Mark)) : Except String (List Order) :=
  (rs.map Prod.fst).eraseDups.mapM fun head => focusOrder l head (atHead head rs)

def resolveValue (l : LanguageDef) (v : String × Nat) : Except String String := do
  let ps ← parameters l v.1
  if ps.length != v.2 then throw s!"wrong value-pattern arity for {v.1}"
  return v.1

def namedOrder (l : LanguageDef) (row : String × List String) : Except String Order := do
  let ps ← parameters l row.1
  if !row.2.Nodup then throw s!"repeated field in {row.1}"
  let slots ← row.2.mapM (field row.1 ps)
  return ⟨row.1,slots.map Fin.val⟩

def resolveOrders (l : LanguageDef) (orders : List (String × List String)) := orders.mapM (namedOrder l)

/-- Both authoring forms share the same target and value-pattern checks. -/
def resolveWith (target : String) (l : LanguageDef) (theoryName : String) (vs : List (String × Nat))
    (orders : Unit → Except String (List Order)) : Except String Spec := do
  if theoryName != target then throw s!"strategy expects {theoryName}, selected {target}"
  let values ← vs.mapM (resolveValue l)
  return ⟨values,← orders ()⟩

def resolve (target : String) (l : LanguageDef) (b : Block) : Except String Spec :=
  resolveWith target l b.theoryName b.values (fun _ => resolveOrders l b.sequences)

def resolveStrategy (target : String) (l : LanguageDef) : StrategyBlock → Except String Spec
  | .structural key _ _ (.words ..) => .error s!"{key}: select the local-word machine"
  | .structural .. => .error "head-value placement requires an unconditional value constructor"
  | .named b => resolve target l b
  | .focus _ theoryName vs rs => resolveWith target l theoryName vs (fun _ => focusOrders l rs)

end Mettapedia.GSLT.Control.AuthoredEvaluation.Named
