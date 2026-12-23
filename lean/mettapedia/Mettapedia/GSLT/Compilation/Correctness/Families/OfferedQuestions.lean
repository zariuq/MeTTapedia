module

public import Mettapedia.GSLT.Compilation.Correctness.Families.GraphFamilies
public import Mettapedia.GSLT.Compilation.Correctness.Families.CheckedInterpretations
public import Mettapedia.GSLT.Compilation.Correctness.Families.RouteQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Families.OpenCompilation

/-!
# Reading questions with offered representatives

A receiving diagram has a language at each of its written addresses. The
stages of a client are read at their own addresses. The arrows between
them and the steps of an offered route are interpretations between two
stages, each checked on its declarations and rules at a finite formation
rank.

A supply can offer several routes at one index and other routes at the
next. A route that cannot be read offers nothing, and leaves all the
other routes in place. The search ranges over indices and formation
ranks, over the cones of the receiving diagram and over proofs.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (Hop ActionOf PositiveImages positive)
open LbnfDecode (Decode)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.FamilyInterpretation.Positive (Arrow Ask Link)
open Mettapedia.GSLT.FamilyInterpretation.Positive.Family (Settled)
open TypedDiagram (InquiryForm Part)

instance : DecidableEq Site := by
  intro a b
  cases a; cases b
  simp only [Site.mk.injEq]
  infer_instance

instance : DecidableEq Vertex := by
  intro a b
  cases a; cases b
  simp only [Vertex.mk.injEq]
  infer_instance

/-- Keep the equation satisfied by a successful reading. -/
def seen {α : Type} : (d : Decode α) → Decode {a // d = .ok a}
  | .ok a => .ok ⟨a,rfl⟩
  | .error m => .error m

theorem to_option {α : Type} {d : Decode α} {a : α} : d.toOption = some a ↔ d = .ok a := by
  cases d <;> simp [Except.toOption]

/-- An address without a language. -/
def nowhere : Vertex := ⟨[],⟨"","",.symbol "relations"⟩⟩

/-- A written interpretation between two languages: the action given by
its label, and an image for every rule and permission of its source. The
addresses at which the label was written have no influence on it. -/
structure Interpreted (r : ModuleGrammar.Reader) (x y : Submission) (label : Atom) where
  hop : Hop
  read : Receiving.readHop r nowhere nowhere x.program y.program label = .ok hop
  action : ActionOf x.program y.program
  acts : Receiving.action hop x.program y.program = some action.val
  images : PositiveImages action (.any y.program)

namespace Interpreted

variable {r : ModuleGrammar.Reader} {x y : Submission} {label : Atom}

theorem anywhere (a : Interpreted r x y label) (v w : Vertex) :
    Receiving.readHop r v w x.program y.program label =
      .ok {a.hop with before := v, after := w} :=
  Receiving.relocate a.read v w

/-- The label determines the interpretation. -/
theorem same (a b : Interpreted r x y label) : a = b := by
  obtain ⟨h,read,act,acts,_⟩ := a
  obtain ⟨h',read',act',acts',_⟩ := b
  cases Except.ok.inj (read.symm.trans read')
  cases Subtype.ext (Option.some.inj (acts.symm.trans acts'))
  rfl

/-- The interpretation also acts on derivations with hypotheses. -/
theorem opens (a : Interpreted r x y label) {k : Nat} (ok : Receiving.openAt a.action a.hop k) :
    Receiving.OpenInterpretation a.action := Receiving.maps_open a.acts ok

/-- Type the images and test every rule within the given bound. -/
def atRank (r : ModuleGrammar.Reader) (k : Nat) (x y : Submission) (label : Atom) :
    Decode (Interpreted r x y label) := do
  let ⟨hop,read⟩ ← seen (Receiving.readHop r nowhere nowhere x.program y.program label)
  match typed : Receiving.atRank hop x.program y.program k with
  | none => throw "no typed interpretation at this rank"
  | some a =>
    if ok : Receiving.admits a hop k then
      have acts := (Receiving.atRank_iff.mp typed).1
      return ⟨hop,read,a,acts,Receiving.admitted_images acts x.stage.formed y.stage.formed ok⟩
    else throw "a rule has no image at this rank"

end Interpreted

/-- The submission presents the theory and the providers written at a site. -/
def Stands (r : ModuleGrammar.Reader) (lookup : String → Option Doc) (s : Site)
    (x : Submission) : Prop :=
  ∃ doc, lookup s.file = some doc ∧
    x.source = ⟨r,doc.input,doc.selection s⟩

theorem Stands.submitted {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {s : Site}
    {x : Submission} (ok : FamilyReading.submit r lookup s = .ok x) : Stands r lookup s x := by
  unfold FamilyReading.submit at ok
  cases h : installSite r lookup s with
  | error m =>
    rw [h] at ok
    contradiction
  | ok a =>
    rw [h] at ok
    cases Except.ok.inj ok
    exact ⟨a.document,a.selected,a.source⟩

/-- A receiving diagram, the language at each address, and the vertices
and arrows found at a formation rank. There can be infinitely many. That
every finite part has a cone is not required here, since the search is
meaningful without it. The comparison with the limit of the diagram has
it as a hypothesis. -/
structure Receiver (r : ModuleGrammar.Reader) (lookup : String → Option Doc) where
  J : Type
  [category : SmallCategory J]
  [decides : DecidableEq J]
  shape : Presentation J
  family : Positive.Family shape
  free : shape.Free
  language : Vertex → Decode Submission
  stands : ∀ {v x}, language v = .ok x → Stands r lookup v.site x
  place : Nat → Vertex → Option J
  placed : ∀ {k v j}, place k v = some j → language v = .ok (family.input j)
  number : Nat → Nat → Option Nat

attribute [instance] Receiver.category Receiver.decides

namespace Receiver

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} (R : Receiver r lookup)

/-- An address together with its language. -/
structure Stage (v : Vertex) where
  input : Submission
  read : R.language v = .ok input

def stageAt (v : Vertex) : Decode (R.Stage v) := do
  let ⟨x,h⟩ ← seen (R.language v)
  return ⟨x,h⟩

variable {R} in
theorem Stage.own {v : Vertex} (x : R.Stage v) {k : Nat} {j : R.J}
    (here : R.place k v = some j) : R.family.input j = x.input :=
  Except.ok.inj ((R.placed here).symm.trans x.read)

/-! ### Routes into the receiving diagram -/

/-- The vertex itself, as the image of its own language. -/
def arrive (j : R.J) : R.family.Offer (R.family.input j) :=
  ⟨j,⟨_,TypedDiagram.identity_typed (R.family.input j)⟩,.stay _ rfl⟩

def after {x y : Submission} (a : ActionOf x.program y.program)
    (images : PositiveImages a (.any y.program)) (o : R.family.Offer y) : R.family.Offer x :=
  ⟨o.landing,Positive.followedBy a o.leg,.join (.one images) o.justified _ rfl⟩

/-- Read the steps of a route from one stage to the next. The last one
has to reach a vertex of the receiving diagram. Every step has a rank of
its own, so steps that are found at different ranks still form a route. -/
def walk (k : Nat) : (v : Vertex) → (x : R.Stage v) → List Atom → Decode (R.family.Offer x.input)
  | v,x,[] =>
    match here : R.place k v with
    | some j => .ok (x.own here ▸ R.arrive j)
    | none => .error "the route ends outside the receiving diagram"
  | _,x,row :: rows => do
    let [address,label] ← fields "to" row | throw "expected a target and an interpretation"
    let w ← vertex address
    let y ← R.stageAt w
    let a ← Interpreted.atRank r k.unpair.1 x.input y.input label
    return R.after a.action a.images (← walk k.unpair.2 w y rows)

/-- The value of an indexed supply at the requested index. -/
def sample : Atom → Atom
  | .expression [.symbol "offered",_,a] => a
  | a => a

/-- The routes offered to one stage. In a record of branches each route
is written next to its stage, and several can have the same stage. Any
other value is offered to all stages alike. -/
def alternatives (v : Vertex) : Atom → List Atom
  | .expression (.symbol "branches" :: rows) => rows.filterMap fun
      | .expression [address,path] => if (vertex address).toOption = some v then some path else none
      | _ => none
  | path => [path]

/-- One number selects an index of the supply and a formation rank. -/
def offered (supply : Nat → Decode Atom) (v : Vertex) (x : R.Stage v) (n : Nat) :
    List (R.family.Offer x.input) :=
  match supply n.unpair.1 with
  | .error _ => []
  | .ok a => (alternatives v (sample a)).filterMap fun path =>
      (fields "via" path >>= R.walk n.unpair.2 v x).toOption

/-- Every route written at every index is offered, at each rank at which
its interpretations pass their checks. -/
theorem offered_iff {supply : Nat → Decode Atom} {v : Vertex} {x : R.Stage v}
    {o : R.family.Offer x.input} :
    (∃ n, o ∈ R.offered supply v x n) ↔ ∃ i k a, supply i = .ok a ∧
      ∃ path ∈ alternatives v (sample a), (fields "via" path >>= R.walk k v x) = .ok o := by
  constructor
  · rintro ⟨n,mem⟩
    unfold offered at mem
    split at mem
    · simp at mem
    · rename_i a read
      obtain ⟨path,listed,found⟩ := List.mem_filterMap.mp mem
      exact ⟨_,_,a,read,path,listed,to_option.mp found⟩
  · rintro ⟨i,k,a,read,path,listed,found⟩
    refine ⟨Nat.pair i k,?_⟩
    simp only [offered,Nat.unpair_pair,read]
    exact List.mem_filterMap.mpr ⟨path,listed,to_option.mpr found⟩

/-! ### The client diagram and its questions -/

def stages : (vs : List Vertex) → Decode (∀ i : Fin vs.length, R.Stage (vs.get i))
  | [] => .ok fun i => i.elim0
  | v :: vs => do
    let x ← R.stageAt v
    let xs ← stages vs
    return Fin.cases x xs

section Client

variable {n : Nat} (address : Fin (n+1) → Vertex) (stage : ∀ i, R.Stage (address i)) (k : Nat)

def position (a : Atom) : Decode (Fin (n+1)) := do
  let v ← vertex a
  let some i := (List.finRange (n+1)).find? fun i => address i = v
    | throw "a stage outside the source diagram"
  return i

def readArrow (row : Atom) : Decode (Arrow fun i => (stage i).input) := do
  let [origin,step] ← fields "arrow" row | throw "expected an origin and a stage map"
  let [target,label] ← fields "to" step | throw "expected a target and an interpretation"
  let i ← position address origin
  let j ← position address target
  let a ← Interpreted.atRank r k (stage i).input (stage j).input label
  return ⟨⟨i,j,a.action⟩,a.images⟩

/-- A closed term as the end of a path between two stages. -/
def closedState (A : Program) (t x : Atom) : Decode A.State := do
  let q ← Questions.between A t x t x
  match shape : Motion.observe q.val with
  | .path a _ =>
    if a.depth = 0 then return ⟨a,((Motion.path_points shape).mp q.property).1⟩
    else throw "a path between two stages needs closed ends"
  | _ => throw "expected a path"

/-- The statements of the search are paths and declared judgments. The
formation judgments of the calculus have their own decision procedure. -/
def positiveOnly (A : Program) (q : A.Claim) : Decode A.Claim :=
  if positive A q then return q else throw "expected a positive judgment"

/-- An interpretation changes the sort of a free name and keeps the
name. Two objects with one name could therefore become the same object at
a later stage. Here every name of a question has one sort. -/
def namesApart (A : Program) (parts : List Atom) : Bool :=
  decide ((ProviderTables.freshNames A.root (.expression parts)).map Prod.snd).Nodup

/-- Both ends of a path, or all parts of a sequent, are read together
when they have one stage. They then share their free names. -/
def readAsk (row : Atom) : Decode (Ask fun i => (stage i).input) := do
  match ← InquiryForm.parse row with
  | .between (.endpoint a t x) (.endpoint b u y) =>
    let i ← position address a
    let j ← position address b
    if i = j then
      unless namesApart (stage i).input.program [t,u,x,y] do throw "a name with two sorts"
      return .sequent i (← positiveOnly _ (← Questions.between (stage i).input.program t x u y))
    else return .between i j (← closedState _ t x) (← closedState _ u y)
  | .judgment (.statement a goal) facts =>
    let i ← position address a
    let given ← facts.mapM fun
      | .statement b fact => do
        unless b == a && fact.context == goal.context do
          throw "a sequent with parts from different contexts"
        return fact.applied
      | _ => throw "expected a judgment"
    unless namesApart (stage i).input.program (goal.context ++ given ++ [goal.applied]) do
      throw "a name with two sorts"
    return .sequent i (← positiveOnly _
      (← Questions.sequent (stage i).input.program goal.context given goal.applied))
  | _ => throw "expected a path or a sequent"

theorem positiveOnly_ok {A : Program} {q p : A.Claim} (ok : positiveOnly A q = .ok p) :
    q = p ∧ positive A p := by
  unfold positiveOnly at ok
  split at ok
  · cases Except.ok.inj ok
    exact ⟨rfl,by assumption⟩
  · contradiction

/-- A question that was read is a path or a declared judgment, and never
a single step. -/
theorem readAsk_settled {row : Atom} {q : Ask fun i => (stage i).input}
    (ok : R.readAsk address stage row = .ok q) : Settled q := by
  obtain ⟨form,_,ok⟩ := SortReadback.bind_ok ok
  split at ok
  · obtain ⟨i,_,ok⟩ := SortReadback.bind_ok ok
    obtain ⟨j,_,ok⟩ := SortReadback.bind_ok ok
    split at ok
    · split at ok
      · obtain ⟨c,typed,ok⟩ := SortReadback.bind_ok ok
        obtain ⟨p,only,ok⟩ := SortReadback.bind_ok ok
        cases Except.ok.inj ok
        obtain ⟨rfl,visible⟩ := positiveOnly_ok only
        obtain ⟨a,b,shape⟩ := Questions.path_shape typed
        exact .sequent visible fun x y seen => by
          rw [shape] at seen
          contradiction
      · contradiction
    · obtain ⟨x,_,ok⟩ := SortReadback.bind_ok ok
      obtain ⟨y,_,ok⟩ := SortReadback.bind_ok ok
      cases Except.ok.inj ok
      exact .between ..
  · obtain ⟨i,_,ok⟩ := SortReadback.bind_ok ok
    obtain ⟨given,_,ok⟩ := SortReadback.bind_ok ok
    split at ok
    · obtain ⟨c,typed,ok⟩ := SortReadback.bind_ok ok
      obtain ⟨p,only,ok⟩ := SortReadback.bind_ok ok
      cases Except.ok.inj ok
      obtain ⟨rfl,visible⟩ := positiveOnly_ok only
      obtain ⟨n,Γ,facts,call,shape,_⟩ := Questions.judgment_shape typed
      exact .sequent visible fun x y seen => by
        rw [shape] at seen
        contradiction
    · contradiction
  · contradiction

end Client

def insideTest (extra : List R.J) (edges : List Nat) : Bool :=
  edges.all fun n => match R.shape.arrows n with
    | some d => decide (d.source ∈ extra.toFinset) && decide (d.target ∈ extra.toFinset)
    | none => false

theorem inside_of_test {extra : List R.J} {edges : List Nat} (ok : R.insideTest extra edges) :
    R.shape.Inside extra.toFinset edges := by
  intro n mem
  have here := List.all_eq_true.mp ok n mem
  split at here
  · rename_i d named
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp here
    exact ⟨d,named,of_decide_eq_true first,of_decide_eq_true last⟩
  · contradiction

/-- The selected source languages, their arrows, the available images
and the part of the target which the cone must cover. This information
is the same for questions formed before or after a choice of images. -/
structure Sources where
  size : Nat
  address : Fin (size+1) → Vertex
  stage : ∀ i, R.Stage (address i)
  arrows : List (Arrow fun i => (stage i).input)
  supply : Nat → Decode Atom
  extra : List R.J
  edges : List Nat
  inside : R.shape.Inside extra.toFinset edges

/-- A batch whose entries already have a single source language or a
pair of separately formed endpoints. -/
structure Problem extends R.Sources where
  asks : List (Ask fun i => (stage i).input)

/-- A written request. The source diagram has stages and arrows. Every
cone has to include the receiving stages and the arrows at the given
indices. -/
structure Request where
  sites : List Vertex
  rows : List Atom
  supply : Nat → Decode Atom
  receiving : List Vertex
  indices : List Nat
  question : Atom

/-- The same request to one stage by itself. Any other stage or arrow
that it names would have to be included as well. -/
def Request.alone (q : Request) (v : Vertex) : Decode Request :=
  if q.receiving ⊆ [v] ∧ q.indices = [] then .ok {q with receiving := [v]}
  else .error "the request names other parts of the receiving diagram"

def sources (k : Nat) (q : Request) : Decode R.Sources := do
  let v :: vs := q.sites | throw "expected a source stage"
  unless (v :: vs).Nodup do throw "a stage is written twice"
  let stage ← R.stages (v :: vs)
  let arrows ← q.rows.mapM (R.readArrow (n := vs.length) (v :: vs).get stage k)
  let extra ← q.receiving.mapM fun v => do
    let some j := R.place k v | throw "a stage outside the receiving diagram"
    return j
  let edges ← q.indices.mapM fun i => do
    let some n := R.number k i | throw "no arrow at this index"
    return n
  if ok : R.insideTest extra edges then
    return ⟨vs.length,(v :: vs).get,stage,arrows,q.supply,extra,edges,R.inside_of_test ok⟩
  else throw "an arrow leaves the receiving stages"

def problem (k : Nat) (q : Request) : Decode R.Problem := do
  let src ← R.sources k q
  let asks ← (TypedDiagram.questions q.question).mapM
    (R.readAsk (n := src.size) src.address src.stage)
  return ⟨src,asks⟩

variable {R} in
theorem problem_settled {k : Nat} {q : Request} {p : R.Problem} (ok : R.problem k q = .ok p) :
    ∀ a ∈ p.asks, Settled a := by
  obtain ⟨src,_,ok⟩ := SortReadback.bind_ok ok
  obtain ⟨asks,read,ok⟩ := SortReadback.bind_ok ok
  cases Except.ok.inj ok
  intro a mem
  obtain ⟨row,_,here⟩ := Mettapedia.Data.List.mapM_success_origin _ _ _ read a mem
  exact R.readAsk_settled _ _ here

namespace Problem

variable {R} (p : R.Problem)

abbrev Choice := ∀ i, R.family.Offer (p.stage i).input

def Offers (a : p.Choice) : Prop := ∀ i, ∃ n, a i ∈ R.offered p.supply (p.address i) (p.stage i) n

def search (n : Nat) : Bool :=
  R.family.offeredSearch R.free (fun i => R.offered p.supply (p.address i) (p.stage i))
    p.size.succ_pos p.extra p.edges (p.arrows.map Arrow.toLink) p.asks n

/-- The search succeeds exactly when some offered images make all the
squares commute eventually and all the questions hold in the limit. -/
theorem compile (cones : R.shape.Supported) :
    (∃ n, p.search n = true) ↔ ∃ a : p.Choice, p.Offers a ∧
      (∀ l ∈ p.arrows.map Arrow.toLink, ∃ k r, R.family.Commutes a l k r) ∧
      ∀ q ∈ p.asks, R.family.Meaning R.free cones a q := by
  refine (R.family.offered_iff R.free _ _ _ _ _ _ cones p.inside).trans ?_
  exact exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun q => imp_congr_right fun _ => R.family.meaning_iff R.free cones a q

/-- When the source diagram has a limit of its own, commuting squares
are the same as a map between the two limits. -/
theorem compile_map (cones : R.shape.Supported)
    (client : (Arrow.shape p.arrows).index.Supported) :
    (∃ n, p.search n = true) ↔ ∃ a : p.Choice, p.Offers a ∧
      (∃ f : ((Arrow.family p.arrows).whole (Arrow.shape p.arrows).graph.free client).value ⟶
          (R.family.whole R.free cones).value,
        ∀ i : (Arrow.shape p.arrows).graph.Index,
          Represents f ((Arrow.shape p.arrows).index.project.obj i)
            (R.shape.project.obj (a ((Arrow.shape p.arrows).graph.name i)).landing)
            (a ((Arrow.shape p.arrows).graph.name i)).justified.translation) ∧
      ∀ q ∈ p.asks, R.family.Meaning R.free cones a q :=
  R.family.offered_map R.free cones (Arrow.family p.arrows) client _ p.size.succ_pos
    p.extra p.edges p.asks (Arrow.lists p.arrows) p.inside

/-- A successful search ends at one stage of the receiving diagram,
where the rules of this stage run the derivations for all questions. -/
theorem execution {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {H : Type}
    (X : Interface.Frames Tm Hom) (o : Obj) (prior : H) :
    (∃ n, p.search n = true) ↔ ∃ a : p.Choice, p.Offers a ∧ ∃ k, ∃ legs : ∀ i, (a i).landing ⟶ k,
      (∃ words more, R.shape.Certified (List.ofFn (fun i => (a i).landing) ++ p.extra).toFinset
        p.edges k words more ∧ ∀ i mem, legs i = more (a i).landing mem) ∧
      (R.family.input k).Witnessed ∧
      (∀ l ∈ p.arrows.map Arrow.toLink, R.family.Commutes a l k legs) ∧
      ∃ cs : Fin p.asks.length → (R.family.input k).Claim,
        (∀ e, R.family.Received a (p.asks.get e) k legs (cs e) ∧
          positive (R.family.input k).program (cs e)) ∧
        (R.family.input k).program.executePlans X o prior cs := by
  refine (R.family.offered_receiver R.free _ p.size.succ_pos p.extra p.edges _ p.asks
    p.inside).trans ?_
  refine exists_congr fun a => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨k,words,more,cone,squares,known⟩
    exact ⟨k,fun i => more _ _,⟨words,more,cone,fun _ _ => rfl⟩,(R.family.input k).witnessed,
      squares,(R.family.answered_by_execution a X o prior p.asks k _).mp known⟩
  · rintro ⟨k,legs,⟨words,more,cone,same⟩,_,squares,run⟩
    have eq : legs = fun i => more (a i).landing
        ((R.family.supply fun i => R.offered p.supply (p.address i) (p.stage i)).landed p.extra a i) :=
      funext fun i => same i _
    subst eq
    exact ⟨k,words,more,cone,squares,
      (R.family.answered_by_execution a X o prior p.asks k _).mpr run⟩

end Problem

#print axioms offered_iff
#print axioms problem_settled
#print axioms Problem.compile
#print axioms Problem.compile_map
#print axioms Problem.execution

end Receiver
end Mettapedia.GSLT.FamilyInterpretation
