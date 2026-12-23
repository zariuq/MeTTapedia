module

public import Mettapedia.GSLT.Compilation.Correctness.Families.IndexedReadings
public import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionSites
public import Mettapedia.GSLT.Compilation.Correctness.Families.PresentedListings
public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectiveFamily

/-!
# Questions of a module file over effective diagrams

A question, the diagram that it starts in and the stages that it names
are written once. The arrows of the receiving diagram and the offered
representatives are functions of the index.

Three kinds of listings are read here. A finite one is accepted with one
cone over all of its arrows. A listing that repeats one interpretation
from each index to the next is accepted when this interpretation passes
its checks. The growing table changes its language at every index, and
its arrows are interpretations by a theorem about all of them.

A receiving stage without arrows is a diagram by itself. The search
visits it when a representative ends there.

For an accepted question the search succeeds exactly when some of the
offered representatives commute with the arrows of the source diagram
and all parts of the question hold in the limit of the receiving one.
If the arrows act on open derivations, this limit can be taken of the
rules of all stages.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open _root_.CategoryTheory
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Value
open Mettapedia.GSLT.FamilyInterpretation
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open DependentJudgments PresentedRoutes IndCompiler IndCompiler.Contextual
open FamilySyntax (Value Row)
open LbnfDecode (Decode)
open SortReadback (bind_ok)
open Mettapedia.GSLT.FamilyInterpretation.Positive (Arrow)
open Mettapedia.GSLT.FamilyInterpretation.Positive.Family (Provable Composable provable_iff)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Document}

/-! ### The request at an index -/

/-- Continue with the value of a closure at an index. -/
def Closure.reads {α : Type} (c : Closure) (file : String) (i : Nat) (f : Atom → Decode α) :
    Decode α := c.sample file i >>= f

theorem Closure.reads_steady {α : Type} {c : Closure} {file : String} (ok : c.ready file) (i j : Nat)
    (f : Atom → Decode α) : c.reads file i f = c.reads file j f := by
  rw [reads,reads,c.constant_index ok i j]

def addresses (row : Atom) : Decode (List Vertex) := do (← fields "stages" row).mapM vertex

/-- The stages of the receiving diagram and the indices of the arrows
that every cone includes. -/
def Target.request (file : String) (i : Nat) : Target → Decode (List Vertex × List Nat)
  | .fragment vs _ ns => do
    let stages ← vs.reads file i addresses
    let indices ← ns.reads file i fun a => do
      (← fields "indices" a).mapM SourceOperands.natural
    return (stages,indices)
  | .diagram vs arrows => do
    let stages ← vs.reads file i addresses
    let indices ← arrows.reads file i fun a => do
      return List.range (← fields "arrows" (Form.entries a).1).length
    return (stages,indices)

theorem Target.request_steady {t : Target} {file : String} (ok : t.ready file) (i j : Nat) :
    t.request file i = t.request file j := by
  cases t <;>
  · obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
    simp only [request,Closure.reads_steady one i j,Closure.reads_steady two i j]

namespace Posed

variable {file family request : String} (p : Posed r lookup file family request)

/-- The request, with the parts that are written once read at an index. -/
def requestAt (i : Nat) : Decode Receiver.Request :=
  p.question.reads file i fun question => match p.form with
  | .generated _ => do
    return ⟨← ownStages question,[],p.form.supply file,[],[],question⟩
  | .refinements t => do
    let own ← ownStages question
    let (vs,ns) ← t.request file i
    unless own ⊆ vs do throw "a question at a stage that is not listed"
    return ⟨own,[],p.form.supply file,vs,ns,question⟩
  | .representatives vs es _ t => do
    let own ← vs.reads file i addresses
    let rows ← es.reads file i (fields "arrows")
    let (into,ns) ← t.request file i
    return ⟨own,rows,p.form.supply file,into,ns,question⟩

/-- A fixed request is independent of the index, even if an earlier
supplier has no sample at some indices. The supplier itself is read
only when searching its offers. -/
theorem request_steady (i j : Nat) : p.requestAt i = p.requestAt j := by
  obtain ⟨parts,asked⟩ := Bool.and_eq_true_iff.mp p.steady
  unfold requestAt
  rw [Closure.reads_steady asked i j]
  congr 1
  funext question
  cases h : p.form with
  | generated => rfl
  | refinements t =>
    rw [h] at parts
    simp only [Target.request_steady (t := t) parts i j]
  | representatives vs es supply t =>
    rw [h] at parts
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp parts
    obtain ⟨v,e⟩ := Bool.and_eq_true_iff.mp one
    simp only [Closure.reads_steady v i j,Closure.reads_steady e i j,
      Target.request_steady two i j]

end Posed

/-! ### The parts of a receiving diagram -/

/-- A receiving stage at which no listed arrow begins or ends is a part
of the diagram by itself. All other stages belong to the listed arrows. -/
inductive Component
  | listed
  | alone (stage : Vertex)

/-- The stage at which a route from this stage ends. -/
def routeEnd (v : Vertex) (path : Atom) : Decode Vertex := do
  match (← fields "via" path).getLast? with
  | none => return v
  | some step =>
    let [address,_] ← fields "to" step | throw "expected a target and an interpretation"
    vertex address

namespace Posed

variable {file family request : String} (p : Posed r lookup file family request)

def arrowsOf : Component → Closure
  | .listed => p.form.arrows
  | .alone _ => ⟨[],.node "arrows" []⟩

/-- The arrow that a part of the receiving diagram has at an index. -/
def row (c : Component) (i : Nat) : Decode Atom := (p.arrowsOf c).sample file i >>= Form.arrowAt i

/-- What the question asks of a part of the receiving diagram. -/
def requestOf (c : Component) (i : Nat) : Decode Receiver.Request := do
  let q ← p.requestAt i
  match c with
  | .listed => return q
  | .alone v => q.alone v

/-- The stages at which the representatives offered at an index end. -/
def landings (i : Nat) : List Vertex :=
  match p.requestAt 0 with
  | .error _ => []
  | .ok q => match q.supply i with
    | .error _ => []
    | .ok a => q.sites.flatMap fun v => (Receiver.alternatives v (Receiver.sample a)).filterMap
        fun path => (routeEnd v path).toOption

def components (i : Nat) : List Component := .listed :: (p.landings i).map .alone

end Posed

/-! ### Listings in which every finite part has a cone -/

/-- A receiving diagram with the given arrows. All of its finite parts
have cones. The test tells whether all arrows act on open derivations. -/
structure Diagram (r : ModuleGrammar.Reader) (lookup : String → Option Document)
    (row : Nat → Decode Atom) (stages : List Vertex) where
  listing : Listing r lookup
  rows : listing.row = row
  named : listing.stages = stages
  laws : listing.Laws
  cones : (listing.presentation laws).Supported
  strict : Bool
  opens : strict → listing.Open

namespace Diagram

def receiver {row stages} (d : Diagram r lookup row stages) : Receiver r lookup :=
  d.listing.receiving d.laws

theorem family_open {row stages} (d : Diagram r lookup row stages) (ok : d.strict) :
    d.receiver.family.Open :=
  d.listing.receiving_open d.laws (d.opens ok)

/-- One of the addresses that a chain passes. -/
def along (address : Nat → Vertex) (stages : List Vertex) : Bool :=
  stages.all fun v => v.indices.head?.any fun n => decide (v = address n)

theorem along_iff {address : Nat → Vertex} {stages : List Vertex} (ok : along address stages) :
    ∀ v ∈ stages, ∃ n, v = address n := by
  intro v mem
  obtain ⟨n,_,here⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp ok v mem)
  exact ⟨n,of_decide_eq_true here⟩

/-! #### A finite listing -/

/-- The arrows and equations of a finite presentation are read at the
same rank. Resolve every law before using edits in a cone. -/
def finite (r : ModuleGrammar.Reader) (lookup : String → Option Document) (c : Closure)
    (file : String) (rank : Nat) (stages : List Vertex) :
    Decode (Diagram r lookup (fun i => c.sample file i >>= Form.arrowAt i) stages) := do
  let ⟨declaration,here⟩ ← seen (c.constant file)
  match h : (Form.entries declaration).1 with
  | .expression (.symbol "arrows" :: rows) => do
    let raw : Listing r lookup := .tested stages fun i => c.sample file i >>= Form.arrowAt i
    let L := raw.installedAt rank.unpair.1
    have bounded : ∀ i a, L.row i = .ok a → i < rows.length := by
      intro i a found
      obtain ⟨b,value,arrow⟩ := bind_ok found
      cases Except.ok.inj ((Closure.sample_of_constant here i).symm.trans value)
      simp only [Form.arrowAt,h,Form.rowAt] at arrow
      split at arrow
      · exact (List.getElem?_eq_some_iff.mp (by assumption)).choose
      · contradiction
    let equations ← fields "equations" (Form.entries declaration).2
    let laws ← L.lawsAt rank.unpair.1 equations
    if ok : L.cone rows.length rank.unpair.1 rank.unpair.2 (L.equations laws) then
      return ⟨L,rfl,rfl,laws,L.supported_of_cone _ _ bounded ok,
        (L.numbers rows.length rank.unpair.1).all fun n =>
          (L.found n).any fun s => Receiving.openAt s.map.action s.map.hop rank,by
        intro all n s found
        have test := List.all_eq_true.mp all n
          (L.numbered bounded (Bool.and_eq_true_iff.mp ok).1 found)
        rw [found] at test
        exact s.map.opens test⟩
    else throw "no cone over the diagram at this rank"
  | _ => throw "expected a finite listing"

/-! #### One interpretation at every index -/

/-- The arrow from an index to the next one between copies of a stage. -/
def copyRow (stage label : Atom) (i : Nat) : Atom :=
  .expression [.symbol "arrow",.expression [.symbol "stage-at",number i,stage],
    .expression [.symbol "to",.expression [.symbol "stage-at",number (i+1),stage],label]]

def copyAddress (v : Vertex) (i : Nat) : Vertex := {v with indices := i :: v.indices}

def copies {stage label : Atom} {v : Vertex} (home : vertex stage = .ok v) (rank : Nat)
    (stages : List Vertex) : Decode (Diagram r lookup (fun i => .ok (copyRow stage label i)) stages) :=
  match lang : FamilyReading.submit r lookup v.site with
  | .error m => .error m
  | .ok x =>
    match test : Interpreted.atRank r rank x x label with
    | .error m => .error m
    | .ok a =>
      if inside : along (copyAddress v) stages then
        let L : Listing r lookup := .tested stages fun i => .ok (copyRow stage label i)
        let place (i : Nat) : Place L.language := ⟨copyAddress v i,x,lang⟩
        have ends (i : Nat) : Ends.read L.language (copyRow stage label i) =
            .ok ⟨place i,place (i+1),label⟩ := by
          have here (k : Nat) : vertex (.expression [.symbol "stage-at",number k,stage]) =
              .ok (copyAddress v k) := by
            rw [vertex,home]
            simp only [bind,Except.bind,natural_number]
            rfl
          have found (k : Nat) : Place.read L.language (copyAddress v k) = .ok (place k) :=
            Place.read_iff.mpr rfl
          simp [Ends.read,copyRow,fields,here,found,bind,Except.bind,pure,Except.pure]
        .ok ⟨L,rfl,rfl,fun _ => none,by
          refine L.supported_of_chain (copyAddress v) ?_ (along_iff inside) ?_ fun i => ⟨rank,?_⟩
          · intro m n eq
            have same : m :: v.indices = n :: v.indices := congrArg Vertex.indices eq
            exact (List.cons.inj same).1
          · intro i e ok
            cases Except.ok.inj (ok.symm.trans (ends i))
            exact ⟨rfl,rfl⟩
          · change (Listing.testAt L.language (fun i => .ok (copyRow stage label i)) i rank).isSome
            unfold Listing.testAt
            change ((Ends.read L.language (copyRow stage label i)).toOption >>= _).isSome
            rw [ends i]
            change ((Interpreted.atRank r rank x x label).toOption >>= _).isSome
            rw [test]
            rfl,Receiving.openAt a.action a.hop rank,by
          intro ok n s found
          obtain ⟨e,he,rest⟩ := Option.bind_eq_some_iff.mp (L.found_check found)
          obtain ⟨b,_,last⟩ := Option.bind_eq_some_iff.mp rest
          cases Option.some.inj last
          cases Except.ok.inj ((to_option.mp he).symm.trans (ends _))
          exact a.same b ▸ a.opens ok⟩
      else .error "a stage outside the chain"

/-- The value of a listing with one interpretation. -/
def copyValue (x : String) (stage label : Value) : Value :=
  .each x (.node "arrow" [.node "index" [.ref x,stage],
    .node "to" [.node "index" [.node "next" [.ref x],stage],label]])

def copyParts : Value → Option (String × Value × Value)
  | .each x (.node "arrow" [.node "index" [_,s],.node "to" [_,m]]) => some (x,s,m)
  | _ => none

/-- The definitions in scope, the stage and its interpretation do not
depend on the index. The arrows then differ in their addresses only. -/
theorem copy_row {rows : List Row} {x : String} {s m : Value} (still : settled rows)
    (one : steady (fun n => n != x && fixed rows n) s)
    (two : steady (fun n => n != x && fixed rows n) m) {file : String} {env : Scope}
    {stage label : Atom} (here : scope file 0 rows = .ok env)
    (first : evaluate file 0 ((x,number 0) :: env) s = .ok stage)
    (last : evaluate file 0 ((x,number 0) :: env) m = .ok label) (i : Nat) :
    ((⟨rows,copyValue x s m⟩ : Closure).sample file i >>= Form.arrowAt i) =
      .ok (copyRow stage label i) := by
  have agree (n : String) (ok : (n != x && fixed rows n) = true) :
      List.lookup n ((x,number i) :: env) = List.lookup n ((x,number 0) :: env) := by
    have other : (n == x) = false := by simpa using (Bool.and_eq_true_iff.mp ok).1
    simp only [List.lookup_cons,other]
  have stageAt := (evaluate_steady (file := file) (i := i) (j := 0) s agree one).trans first
  have labelAt := (evaluate_steady (file := file) (i := i) (j := 0) m agree two).trans last
  have own : evaluate file i ((x,number i) :: env) (.ref x) = .ok (number i) := by
    simp only [evaluate,Values.read_list,List.lookup_cons_self]
  have next : evaluate file i ((x,number i) :: env) (.node "next" [.ref x]) =
      .ok (number (i+1)) := by
    rw [evaluate_node (by decide) (by decide)]
    simp only [List.mapM_cons,List.mapM_nil,own,bind,Except.bind,pure,Except.pure,build,
      natural_number]
  have index {k : Value} {j : Nat} (at' : evaluate file i ((x,number i) :: env) k = .ok (number j)) :
      evaluate file i ((x,number i) :: env) (.node "index" [k,s]) =
        .ok (.expression [.symbol "stage-at",number j,stage]) := by
    rw [evaluate_node (by decide) (by decide)]
    simp only [List.mapM_cons,List.mapM_nil,at',stageAt,bind,Except.bind,pure,Except.pure,build]
  have target : evaluate file i ((x,number i) :: env)
      (.node "to" [.node "index" [.node "next" [.ref x],s],m]) =
        .ok (.expression [.symbol "to",.expression [.symbol "stage-at",number (i+1),stage],label]) := by
    rw [evaluate_node (by decide) (by decide)]
    simp only [List.mapM_cons,List.mapM_nil,index next,labelAt,bind,Except.bind,pure,Except.pure]
    rfl
  have body : evaluate file i ((x,number i) :: env)
      (.node "arrow" [.node "index" [.ref x,s],.node "to" [.node "index" [.node "next" [.ref x],s],m]]) =
        .ok (copyRow stage label i) := by
    rw [evaluate_node (by decide) (by decide)]
    simp only [List.mapM_cons,List.mapM_nil,index own,target,bind,Except.bind,pure,Except.pure]
    rfl
  have whole : (⟨rows,copyValue x s m⟩ : Closure).read file i =
      .ok (.expression [.symbol "offered",number i,copyRow stage label i]) := by
    change (scope file i rows >>= fun env => evaluate file i env (copyValue x s m)) = _
    rw [scope_settled (j := 0) rows still,here]
    change evaluate file i env (copyValue x s m) = _
    rw [copyValue,evaluate,Values.checking_list,Values.push_list,body]
    rfl
  rw [Closure.sample_of_read whole]
  rfl

def uniform (r : ModuleGrammar.Reader) (lookup : String → Option Document) (c : Closure)
    (file : String) (rank : Nat) (stages : List Vertex) :
    Decode (Diagram r lookup (fun i => c.sample file i >>= Form.arrowAt i) stages) :=
  match copyParts c.value with
  | none => .error "expected one arrow for each index"
  | some (x,s,m) =>
    if ok : c.value = copyValue x s m ∧ settled c.before ∧
        steady (fun n => n != x && fixed c.before n) s ∧
        steady (fun n => n != x && fixed c.before n) m then
      match here : scope file 0 c.before with
      | .error e => .error e
      | .ok env =>
        match first : evaluate file 0 ((x,number 0) :: env) s with
        | .error e => .error e
        | .ok stage =>
          match last : evaluate file 0 ((x,number 0) :: env) m with
          | .error e => .error e
          | .ok label =>
            match home : vertex stage with
            | .error e => .error e
            | .ok _ => do
              let d ← copies (r := r) (lookup := lookup) (label := label) home rank stages
              return {d with rows := d.rows.trans (funext fun i => by
                have row := copy_row ok.2.1 ok.2.2.1 ok.2.2.2 here first last i
                rw [← ok.1] at row
                exact row.symm)}
    else .error "the arrows do not repeat one interpretation"

/-! #### The growing table -/

def growing (r : ModuleGrammar.Reader) (lookup : String → Option Document) (c : Closure)
    (file : String) (stages : List Vertex) :
    Decode (Diagram r lookup (fun i => c.sample file i >>= Form.arrowAt i) stages) :=
  match found : GrowingTable.recognize c with
  | none => .error "expected the generator of a growing table"
  | some ν =>
    match here : scope file 0 c.before with
    | .error e => .error e
    | .ok _ => do
      let a ← GrowingTable.chain ν r lookup file
      if names : Receiving.ownNames a.start.submission.program then
        if inside : along (GrowingTable.entry ν file) stages then
          have written (i : Nat) : (c.sample file i >>= Form.arrowAt i) =
              .ok (GrowingTable.arrowRow ν file i) := by
            rw [Closure.sample_of_read (GrowingTable.recognize_read found here i)]
            rfl
          return ⟨a.listing names stages written,rfl,rfl,fun _ => none,
            a.supported names stages written (along_iff inside),true,
            fun _ => a.listing_open names stages written⟩
        else throw "a stage outside the chain"
      else throw "two judgments have the same name"

/-- Try the three kinds of listings. -/
def find (r : ModuleGrammar.Reader) (lookup : String → Option Document) (c : Closure)
    (file : String) (rank : Nat) (stages : List Vertex) :
    Decode (Diagram r lookup (fun i => c.sample file i >>= Form.arrowAt i) stages) :=
  match growing r lookup c file stages with
  | .ok d => .ok d
  | .error _ => match uniform r lookup c file rank stages with
    | .ok d => .ok d
    | .error _ => finite r lookup c file rank stages

end Diagram

/-! ### The theorem for the questions of a file -/

/-- A question together with a part of its receiving diagram. The reading
fixes the languages, the action of every written interpretation and the
statements that are asked. It does not say that any of them hold. -/
structure Accepted {file family request : String} (p : Posed r lookup file family request)
    (c : Component) where
  request : Receiver.Request
  asked : p.requestOf c 0 = .ok request
  diagram : Diagram r lookup (p.row c) request.receiving
  rank : Nat
  problem : diagram.receiver.Problem
  reads : diagram.receiver.problem rank request = .ok problem

namespace Accepted

variable {file family request : String} {p : Posed r lookup file family request} {c : Component}

def find (p : Posed r lookup file family request) (c : Component) (rank : Nat) :
    Decode (Accepted p c) :=
  match asked : p.requestOf c 0 with
  | .error e => .error e
  | .ok q =>
    match Diagram.find r lookup (p.arrowsOf c) file rank q.receiving with
    | .error e => .error e
    | .ok d =>
      match reads : d.receiver.problem rank q with
      | .error e => .error e
      | .ok b => .ok ⟨q,asked,d,rank,b,reads⟩

variable (a : Accepted p c)

/-- Every arrow of the receiving diagram is written at its index, between
the languages of its ends and with the action of its label. -/
theorem arrows {n : Nat} {g : Generator a.diagram.listing.Point (Step r a.diagram.listing.language)}
    (here : a.diagram.listing.generators n = some g) :
    ∃ row, p.row c n.unpair.1 = .ok row ∧
      Ends.read a.diagram.listing.language row = .ok g.label.toEnds := by
  have found := a.diagram.listing.found_check (a.diagram.listing.generators_iff.mp here).1
  obtain ⟨row,read,ends⟩ := bind_ok (a.diagram.listing.check_ends found)
  exact ⟨row,by rw [← a.diagram.rows]; exact read,ends⟩

/-- Some of the offered representatives make all arrows of the source
diagram commute, and all parts of the question hold in the limit of the
receiving diagram. -/
def Holds : Prop :=
  ∃ e : a.problem.Choice, a.problem.Offers e ∧
    (∀ l ∈ a.problem.arrows.map Arrow.toLink,
      ∃ k legs, a.diagram.receiver.family.Commutes e l k legs) ∧
    ∀ q ∈ a.problem.asks, a.diagram.receiver.family.Meaning
      a.diagram.receiver.free a.diagram.cones e q

theorem compile : (∃ n, a.problem.search n = true) ↔ a.Holds :=
  a.problem.compile a.diagram.cones

/-- With a cone for every finite part of the source diagram, commuting
representatives are a map between the two limits. -/
theorem compile_map (client : (Arrow.shape a.problem.arrows).index.Supported) :
    (∃ n, a.problem.search n = true) ↔ ∃ e : a.problem.Choice, a.problem.Offers e ∧
      (∃ f : ((Arrow.family a.problem.arrows).whole
            (Arrow.shape a.problem.arrows).graph.free client).value ⟶
          (a.diagram.receiver.family.whole a.diagram.receiver.free
            a.diagram.cones).value,
        ∀ i : (Arrow.shape a.problem.arrows).graph.Index,
          Represents f ((Arrow.shape a.problem.arrows).index.project.obj i)
            (a.diagram.receiver.shape.project.obj
              (e ((Arrow.shape a.problem.arrows).graph.name i)).landing)
            (e ((Arrow.shape a.problem.arrows).graph.name i)).justified.translation) ∧
      ∀ q ∈ a.problem.asks, a.diagram.receiver.family.Meaning
        a.diagram.receiver.free a.diagram.cones e q :=
  a.problem.compile_map a.diagram.cones client

/-- If the arrows act on open derivations, the search decides what the
rules of all stages prove together. For a question about a path, path
answers have to compose from its first state. -/
theorem compile_rules (strict : a.diagram.strict)
    (sorts : ∀ e : a.problem.Choice, ∀ q ∈ a.problem.asks,
      Composable (t := a.diagram.receiver.family) e q) :
    (∃ n, a.problem.search n = true) ↔ ∃ e : a.problem.Choice, a.problem.Offers e ∧
      (∀ l ∈ a.problem.arrows.map Arrow.toLink,
        ∃ k legs, a.diagram.receiver.family.Commutes e l k legs) ∧
      ∀ q ∈ a.problem.asks, Provable (t := a.diagram.receiver.family)
        (a.diagram.family_open strict)
        a.diagram.receiver.free a.diagram.cones e q := by
  refine a.compile.trans (exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun q => forall_congr' fun mem => ?_)
  exact (provable_iff _ _ _ _ (Receiver.problem_settled a.reads q mem)
    (sorts e q mem)).symm

/-- A successful search ends at one stage of the receiving diagram,
where one execution of its rules answers all parts of the question. -/
theorem execution {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {H : Type}
    (X : Interface.Frames Tm Hom) (o : Obj) (prior : H) :
    a.Holds ↔ ∃ e : a.problem.Choice, a.problem.Offers e ∧
      ∃ k, ∃ legs : ∀ i, (e i).landing ⟶ k,
      (∃ words more, a.diagram.receiver.shape.Certified
        (List.ofFn (fun i => (e i).landing) ++ a.problem.extra).toFinset
        a.problem.edges k words more ∧ ∀ i mem, legs i = more (e i).landing mem) ∧
      (a.diagram.receiver.family.input k).Witnessed ∧
      (∀ l ∈ a.problem.arrows.map Arrow.toLink,
        a.diagram.receiver.family.Commutes e l k legs) ∧
      ∃ cs : Fin a.problem.asks.length → (a.diagram.receiver.family.input k).Claim,
        (∀ i, a.diagram.receiver.family.Received e (a.problem.asks.get i) k legs (cs i) ∧
          Receiving.positive (a.diagram.receiver.family.input k).program (cs i)) ∧
        (a.diagram.receiver.family.input k).program.executePlans X o prior cs :=
  a.compile.symm.trans (a.problem.execution X o prior)

end Accepted

namespace Posed

variable {file family request : String} (p : Posed r lookup file family request)

/-- The whole search for an answer. One number selects an index of the
supply, a rank for the readings and a bound for the search in each part
of the receiving diagram. -/
def search (n : Nat) : Bool :=
  (p.components n.unpair.1).any fun c => match Accepted.find p c n.unpair.2.unpair.1 with
    | .ok a => a.problem.search n.unpair.2.unpair.2
    | .error _ => false

/-- The search succeeds exactly when the question is read and holds in
one of the parts of the receiving diagram. -/
theorem compile : (∃ n, p.search n = true) ↔
    ∃ i, ∃ c ∈ p.components i, ∃ k a, Accepted.find p c k = .ok a ∧ a.Holds := by
  constructor
  · rintro ⟨n,ok⟩
    obtain ⟨c,mem,ok⟩ := List.any_eq_true.mp ok
    split at ok
    · rename_i a found
      exact ⟨_,c,mem,_,a,found,a.compile.mp ⟨_,ok⟩⟩
    · contradiction
  · rintro ⟨i,c,mem,k,a,found,holds⟩
    obtain ⟨m,ok⟩ := a.compile.mpr holds
    refine ⟨Nat.pair i (Nat.pair k m),?_⟩
    unfold search
    simp only [Nat.unpair_pair]
    exact List.any_eq_true.mpr ⟨c,mem,by rw [found]; exact ok⟩

end Posed

/-! ### Examples -/

/-- The empty route stays at its stage. A longer one ends at the target
of its last step. -/
example (v : Vertex) : routeEnd v (.expression [.symbol "via"]) = .ok v := rfl

example (v : Vertex) : routeEnd v (.expression [.symbol "via",
    .expression [.symbol "to",.expression [.symbol "stage",.grounded (.string "F.module"),
      .grounded (.string "A")],.symbol "f"],
    .expression [.symbol "to",.expression [.symbol "stage",.grounded (.string "F.module"),
      .grounded (.string "B")],.symbol "g"]]) =
      .ok ⟨[],⟨"F.module","B",.symbol "relations"⟩⟩ := rfl

/-- A fragment that names this stage alone can be received there. A
second stage, or an arrow that has to be included, excludes this. -/
example (q : Receiver.Request) (v : Vertex) (h : q.receiving = [v]) (none : q.indices = []) :
    q.alone v = .ok {q with receiving := [v]} := by simp [Receiver.Request.alone,h,none]

example (q : Receiver.Request) (v w : Vertex) (other : w ≠ v) (h : q.receiving = [v,w]) :
    ¬ ∃ q', q.alone v = .ok q' := by simp [Receiver.Request.alone,h,other]

example (q : Receiver.Request) (v : Vertex) (n : Nat) (h : q.indices = [n]) :
    ¬ ∃ q', q.alone v = .ok q' := by simp [Receiver.Request.alone,h]

#print axioms Accepted.arrows
#print axioms Accepted.compile
#print axioms Accepted.compile_map
#print axioms Accepted.compile_rules
#print axioms Accepted.execution
#print axioms Posed.compile
#print axioms Posed.request_steady
#print axioms Diagram.copy_row
#print axioms Diagram.find
#print axioms Accepted.find

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
