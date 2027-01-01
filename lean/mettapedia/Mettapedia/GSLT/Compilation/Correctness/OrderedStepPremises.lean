module

public import Mettapedia.GSLT.Compilation.Correctness.SelectedRootImages
public import Mettapedia.GSLT.Compilation.Correctness.OpenEventDerivations

/-!
# Factoring a conditional firing at its actual calls

The local part of an inference reads the installed rule, its match,
and the bindings passed between premises. At each step premise the
reader retains the requested term, its local depth, the selected
child proof and its claimed result. No search for a proof is involved.

For a rule whose premises are ordinary or scoped steps, the ordered
list returned here is sufficient and necessary. The theorem applies
to any number of premises and does not require distinct calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep

local instance : DecidableEq Witness := witnessEq

structure Call where
  depth : Nat
  start : Pattern
  proof : Witness
  finish : Pattern
  deriving DecidableEq

def Call.valid (env : Engine.RelationEnv) (L : LanguageDef.Source) (a : Call) :=
  StepValid env L a.start a.proof a.finish

abbrev schematic := Inputs.schematic

/-- All tests of a step premise except the subderivation itself. -/
def extract (s : Frame) (bs : Bindings) (p : Premise) (w : Witness) :
    Option (Call × Bindings) := do
  let .premiseStep d y ms result := w | none
  let (l,r) ← stepEndpoints p
  let depth := schematic.level s p
  let x ← schematic.request? s bs depth l result
  guard (ms ∈ schematic.outputs s depth r y (schematic.enter? bs l result))
  guard (schematic.resolve? bs l ms result = some result)
  return (⟨depth,x,d,y⟩,result)

def ordered (s : Frame) (bs : Bindings) :
    List Premise → List Witness → Option (List Call × Bindings)
  | [],[] => some ([],bs)
  | p :: ps,w :: ws => do
    let (a,next) ← extract s bs p w
    let (cs,result) ← ordered (schematic.next s) next ps ws
    return (a :: cs,result)
  | _,_ => none

def children (L : LanguageDef.Source) (x : Pattern) (w : Witness) (y : Pattern) :
    Option (List Call) := do
  let .rule i bs ws := w | none
  let r ← L.rewrites[i]?
  guard (bs ∈ schematic.matchLeft r x)
  let (cs,result) ← ordered (schematic.start r) bs r.premises ws
  guard (ruleReduct? r result .schematic = some y)
  return cs

/-- The fragment is syntactic. Relation queries and quantified bodies
use a different kind of witness and cannot be dropped. -/
def IsCall (w : Witness) := ∃ d y bs result, w = .premiseStep d y bs result

def Conditional (w : Witness) := match w with
  | .rule _ _ ws => ∀ h ∈ ws, IsCall h
  | _ => False

variable {E : Engine.RelationEnv} {L : LanguageDef.Source} {s : Frame}
  {bs result : Bindings} {p : Premise} {w : Witness}
  {ps : List Premise} {ws : List Witness} {x y : Pattern}

theorem passed {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  by_contra no
  simp [guard,no] at h

theorem extract_iff :
    (∃ c, extract s bs p w = some (c,result) ∧ c.valid E L) ↔
      IsCall w ∧ PremiseValid E L s bs p w result := by
  constructor
  · rintro ⟨c,h,valid⟩
    cases w <;> try contradiction
    case premiseStep d u ms z =>
      simp only [extract,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨l,r⟩,ends,inst,ask,_,matched,_,merged,eq,rfl⟩ := h
      subst c
      exact ⟨⟨_,_,_,_,rfl⟩,.step ends ask valid (passed matched) (passed merged)⟩
  · rintro ⟨is,valid⟩
    cases valid with
    | base | forAll => obtain ⟨_,_,_,_,impossible⟩ := is; cases impossible
    | @step _ _ ms _ _ source target inst cand d ends ask taken outputs merged =>
      refine ⟨⟨schematic.level s p,inst,d,cand⟩,?_,taken⟩
      simp only [extract,ends,ask,Option.bind_eq_bind,Option.bind_some,outputs,
        merged,guard,ite_true,Option.pure_def]

theorem ordered_iff :
    (∃ cs, ordered s bs ps ws = some (cs,result) ∧ ∀ c ∈ cs, c.valid E L) ↔
      (∀ w ∈ ws, IsCall w) ∧ PremisesValid E L s bs ps ws result := by
  induction ps generalizing s bs ws with
  | nil =>
    cases ws with
    | nil =>
      simp only [ordered,Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨_,⟨rfl,rfl⟩,_⟩
        exact ⟨(fun _ h => nomatch h),.nil _⟩
      · rintro ⟨_,valid⟩
        cases valid
        exact ⟨[],⟨rfl,rfl⟩,fun _ h => nomatch h⟩
    | cons =>
      constructor
      · rintro ⟨_,h,_⟩; cases h
      · rintro ⟨_,h⟩; cases h
  | cons p ps ih =>
    cases ws with
    | nil =>
      constructor
      · rintro ⟨_,h,_⟩; cases h
      · rintro ⟨_,h⟩; cases h
    | cons w ws =>
      constructor
      · rintro ⟨cs,h,supply⟩
        simp only [ordered,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨⟨first,m⟩,head,⟨rest,t⟩,tail,rfl,rfl⟩ := h
        obtain ⟨is,one⟩ := extract_iff.mp ⟨_,head,supply _ List.mem_cons_self⟩
        obtain ⟨all,more⟩ := ih.mp ⟨_,tail,fun c h => supply c (List.mem_cons_of_mem _ h)⟩
        exact ⟨List.forall_mem_cons.mpr ⟨is,all⟩,.cons one more⟩
      · rintro ⟨all,valid⟩
        obtain ⟨is,rest⟩ := List.forall_mem_cons.mp all
        cases valid with
        | cons one more =>
          obtain ⟨c,h,ok⟩ := extract_iff.mpr ⟨is,one⟩
          obtain ⟨cs,found,yes⟩ := ih.mpr ⟨rest,more⟩
          exact ⟨c :: cs,by simp [ordered,h,found],List.forall_mem_cons.mpr ⟨ok,yes⟩⟩

theorem children_iff :
    (∃ cs, children L x w y = some cs ∧ ∀ c ∈ cs, c.valid E L) ↔
      Conditional w ∧ StepValid E L x w y := by
  constructor
  · rintro ⟨cs,h,supply⟩
    cases w <;> try contradiction
    case rule i b ws =>
      simp only [children,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨r,site,_,initial,⟨calls,final⟩,read,_,out,rfl⟩ := h
      obtain ⟨all,ok⟩ := ordered_iff.mp ⟨_,read,supply⟩
      exact ⟨all,.rule site (passed initial) ok (passed out)⟩
  · rintro ⟨all,valid⟩
    cases valid with
    | rule found initial args last =>
      obtain ⟨cs,read,supply⟩ := ordered_iff.mpr ⟨all,args⟩
      exact ⟨cs,by simp [children,found,initial,read,last,guard],supply⟩

#print axioms children_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered
