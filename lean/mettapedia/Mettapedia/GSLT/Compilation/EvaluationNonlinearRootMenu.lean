module

public import Mettapedia.GSLT.Compilation.EvaluationNonlinearRootTest
public import Mettapedia.Logic.Relation.BoundedReachability
import all Mettapedia.GSLT.Compilation.EvaluationNativeRootFallback
import all Mettapedia.GSLT.Compilation.EvaluationRootFallbackExecution

/-! # Selecting the complete root menu after constructor comparisons

The test chain establishes that at least one original rule applies. A
positive transfers to all original wrappers in declaration order. A miss
of the final test transfers to the unchanged return. Intermediate tests
and comparison states are ordinary firings in the inspected table.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ConstructorEquality.Probe
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open NativeRootFallback (Wrapped edges scanEvents scanEvents_exact)
open LinearRootPatterns (shape outcomes)
open private deliver_list root_label from Mettapedia.GSLT.Compilation.EvaluationRootFallbackExecution
open Mettapedia.GSLT.Compilation.NativeRootFallback (label)
open private filter_edges from Mettapedia.GSLT.Compilation.EvaluationNativeRootFallback
open Mettapedia.GSLT.Compilation.NativeRootFallback (wrap)
open Mettapedia.GSLT.Compilation.NativeRootFallback (wrap?)

inductive Chain (l target : LanguageDef.Source) (sorts : List String) (head sort offer stop : String) (arity : Nat) :
    String → List RewriteRule → Type where
  | nil : Chain l target sorts head sort offer stop arity stop []
  | cons {stage next r rs} (test : Test l target sorts head sort stage offer next r) (same : test.arity = arity)
      (rest : Chain l target sorts head sort offer stop arity next rs) :
      Chain l target sorts head sort offer stop arity stage (r::rs)

def anyMatch (rows : List RewriteRule) (t : Pattern) := rows.any fun r => !(matchPattern r.left t).isEmpty

theorem Chain.settles {l target sorts head sort offer stop arity stage rows}
    (chain : Chain l target sorts head sort offer stop arity stage rows) (comp : Wire.Installed l target sorts)
    (xs : List Pattern) (len : xs.length = arity) (typed : Object (Wire.signature l) sort (.apply head xs))
    (constructorData : Control.Conforms (NativeRootFallback.signature l) sort (.apply head xs))
    (k : Pattern) (rel : Engine.RelationEnv) :
    let t := Pattern.apply head xs
    ∃ n, Forced l target rel n (state stage t k) (state (if anyMatch rows t then offer else stop) t k) := by
  intro t
  induction chain with
  | nil => exact ⟨0,.nil _⟩
  | @cons stage next r rs test same rest ih =>
    obtain ⟨m,_,here⟩ := test.settles comp xs (len.trans same.symm) typed constructorData k rel
    cases decision : (matchPattern r.left t).isEmpty with
    | false =>
      change (matchPattern r.left (.apply head xs)).isEmpty = false at decision
      refine ⟨m,?_⟩
      simpa [t,anyMatch,decision] using here
    | true =>
      change (matchPattern r.left (.apply head xs)).isEmpty = true at decision
      obtain ⟨n,later⟩ := ih
      have move : Forced l target rel m (state stage t k) (state next t k) := by simpa [t,decision] using here
      exact ⟨m+n,by simpa [anyMatch,t,decision] using move.append later⟩

def readChain (l target : LanguageDef.Source) (sorts : List String) (head sort offer stop : String) (arity : Nat) :
    (i : Nat) → (stage : String) → (rows : List RewriteRule) →
      Except String (Chain l target sorts head sort offer stop arity stage rows)
  | _,stage,[] => if eq : stage = stop then return eq ▸ .nil else throw s!"{head}: final miss changes the return stage"
  | i,stage,r::rs => do
    let next := if rs.isEmpty then stop else "CekTest_" ++ head ++ "_" ++ toString (i+1)
    let test ← readTest l target sorts head sort stage offer next arity r
    if len : test.arity = arity then
      return .cons test len (← readChain l target sorts head sort offer stop arity (i+1) next rs)
    else throw s!"{head}: incorrect test arity"

structure Hit (offer dest : String) where
  source : RewriteRule
  output : NativeRootFallback.Sh
  parsed : shape source.right = some output
  implicit_ : source.bindings = none
  capture : leftByCapture source = true
  keeps : readsByCapture source = true
  unconditional : source.premises = []
  physical : Wrapped offer dest source.left source.right
  name_eq : physical.row.name = source.name

def hit? (offer dest sort : String) (pair_ : RewriteRule × RewriteRule) : Option (Hit offer dest) := do
  let (r,row) := pair_
  let ⟨sh,parsed⟩ ← (shape r.right).attach
  let hit ← wrap? offer dest r.left r.right row
  if valid : r.bindings = none ∧ leftByCapture r = true ∧ readsByCapture r = true ∧
      r.premises = [] ∧ hit.row.name = r.name ∧
      hit.row.typeContext.Perm (r.typeContext ++ [(hit.k,.base (EvaluationStructuralValues.NativeTable.layout.kont sort))]) then
    let ⟨plain,capture,keeps,quiet,name,_⟩ := valid
    return ⟨r,sh,parsed,plain,capture,keeps,quiet,hit,name⟩
  else none

private theorem Hit.physical_menu {o d} (h : Hit o d) (t k : Pattern) :
    outcomes h.physical.row (state o t k) = (outcomes h.source t).map (fun v => state d v k) := by
  change outcomes h.physical.row (wrap o t k) = _
  rw [h.physical.firings h.parsed,
    LinearRootPatterns.outcomes_plain _ _ h.implicit_ h.capture (keepsCaptures_of_readsByCapture h.keeps) h.parsed,
    List.map_map]
  rfl

structure Installed (p : EvaluationLocalWords.Program) (mode head : String) (table : EvaluationStructuralValues.NativeTable.Table) where
  site : NativeRootFallback.Site p mode head
  authored : NativeRootFallback.site p mode head = .ok site
  sortedFrames : site.frames {p.presentation with rewrites := table.rows} = true
  sorts : List String
  cmp : Wire.Installed p.presentation {p.presentation with rewrites := table.rows} sorts
  chain : Chain p.presentation {p.presentation with rewrites := table.rows} sorts head site.constructor.category
    ("CekOffer_" ++ head) (EvaluationStructuralValues.NativeTable.layout.ret site.constructor.category) site.constructor.params.length
    site.stage (p.presentation.rewrites.filter (Control.LocalStrategy.candidateAt head))
  hits : List (Hit ("CekOffer_" ++ head) (EvaluationStructuralValues.NativeTable.layout.eval site.constructor.category))
  original : hits.map Hit.source = p.presentation.rewrites.filter (Control.LocalStrategy.candidateAt head)
  physical : hits.map (fun h => h.physical.row) = table.rows.filter (Control.LocalStrategy.candidateAt ("CekOffer_" ++ head))
  identities : (table.rows.map RewriteRule.name).Nodup ∧ (p.presentation.rewrites.map RewriteRule.name).Nodup
  constructors : (p.presentation.terms.map GrammarRule.label).Nodup

def repeatedSorts (rows : List RewriteRule) := (rows.flatMap fun r =>
  (r.left.freeFvarNames.filter (fun x => 1 < r.left.freeFvarNames.count x)).map (sortOf r)).dedup

def childSorts (l : LanguageDef.Source) (s : String) := (Wire.declarations l).flatMap fun entry =>
  if entry.2.1 == s then entry.2.2 else []

def carrier (l : LanguageDef.Source) (seeds : List String) :=
  (seeds ++ (Wire.declarations l).flatMap (fun entry => entry.2.2)).toFinset

/-- Derive the transitive comparison signature from the repeated variables
in the source clauses. Ordinary fields can cross sorts at every depth. -/
def comparisonSorts (l : LanguageDef.Source) (rows : List RewriteRule) : List String :=
  let seeds := repeatedSorts rows
  Mettapedia.Logic.Relation.saturateNames (childSorts l) (carrier l seeds).card seeds

theorem comparisonSorts_exact (l : LanguageDef.Source) (rows : List RewriteRule) (s : String) :
    s ∈ comparisonSorts l rows ↔ ∃ seed ∈ repeatedSorts rows,
      Relation.ReflTransGen (fun owner child => child ∈ childSorts l owner) seed s := by
  let seeds := repeatedSorts rows
  let all_ := carrier l seeds
  have inside : seeds.toFinset ⊆ all_ := by
    intro x h; simp only [all_,carrier,List.mem_toFinset,List.mem_append]; exact .inl (List.mem_toFinset.mp h)
  have closed_ (owner) (_ : owner ∈ all_) : (childSorts l owner).toFinset ⊆ all_ := by
    intro x h
    obtain ⟨entry,mem,hit⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
    split at hit <;> try contradiction
    exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨entry,mem,hit⟩))
  have unique : seeds.Nodup := List.nodup_dedup _
  change s ∈ Mettapedia.Logic.Relation.saturateNames (childSorts l) all_.card seeds ↔ _
  rw [←List.mem_toFinset,Mettapedia.Logic.Relation.saturateNames_refines _ _ _ unique]
  simpa only [List.mem_toFinset] using
    (Mettapedia.Logic.Relation.mem_saturate_of_carrier_iff (next := fun s => (childSorts l s).toFinset) inside closed_ (target := s))

def qualify (p : EvaluationLocalWords.Program) (key head theoryName : String) (table : EvaluationStructuralValues.NativeTable.Table)
    : Except String (Installed p key head table) := do
  unless table.name = theoryName do throw s!"table for {table.name}, expected {theoryName}"
  match read : NativeRootFallback.site p key head with
  | .error msg => throw msg
  | .ok site => do
    let target := {p.presentation with rewrites := table.rows}
    let offer := "CekOffer_" ++ head
    let sort := site.constructor.category
    let rows := p.presentation.rewrites.filter (Control.LocalStrategy.candidateAt head)
    let sorts := comparisonSorts p.presentation rows
    let some cmp := Wire.install p.presentation target sorts | throw s!"{head}: incomplete or overlapping equality machine"
    let physical := table.rows.filter (Control.LocalStrategy.candidateAt offer)
    unless rows.any (fun r => !r.left.freeFvarNames.Nodup) do throw s!"{head}: no repeated root variable"
    let chain ← readChain p.presentation target sorts head sort offer (EvaluationStructuralValues.NativeTable.layout.ret sort)
      site.constructor.params.length 0 site.stage rows
    let some hits := (rows.zip physical).mapM (hit? offer (EvaluationStructuralValues.NativeTable.layout.eval sort) sort)
      | throw s!"{head}: altered guest occurrence or continuation"
    if ok : site.frames target = true ∧ hits.map Hit.source = rows ∧ hits.map (fun h => h.physical.row) = physical ∧
        (table.rows.map RewriteRule.name).Nodup ∧ (p.presentation.rewrites.map RewriteRule.name).Nodup ∧ (p.presentation.terms.map GrammarRule.label).Nodup then
      return ⟨site,read,ok.1,sorts,cmp,chain,hits,ok.2.1,ok.2.2.1,⟨ok.2.2.2.1,ok.2.2.2.2.1⟩,ok.2.2.2.2.2⟩
    else throw s!"{head}: incomplete ordered inventory or incorrect frame"

private theorem by_hits {o d} (hs : List (Hit o d)) (t : Pattern) :
    (edges (hs.map Hit.source) (fun r => some r.name) t).isEmpty = !(anyMatch (hs.map Hit.source) t) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [edges,List.map_cons,List.flatMap_cons,List.isEmpty_append,List.isEmpty_map,
      LinearRootPatterns.outcomes_plain _ _ h.implicit_ h.capture (keepsCaptures_of_readsByCapture h.keeps) h.parsed]
      at ih ⊢
    simpa [anyMatch,edges] using congrArg (fun z => (matchPattern h.source.left t).isEmpty && z) ih

/-- All source candidates are present at the shared offer, including two
proofs with the same endpoint. The preliminary scan picks no winner. -/
theorem Installed.menu {p mode head table} (cert : Installed p mode head table) (xs : List Pattern) (k : Pattern) :
    let t := Pattern.apply head xs
    let o := "CekOffer_" ++ head
    let target := {p.presentation with rewrites := table.rows}
    let guest := scanEvents p.presentation (fun r => some r.name) t
    scanEvents target (SymbolicTransfer.guestTag p.presentation) (state o t k) =
        guest.map (fun (id,v) => (id,state (EvaluationStructuralValues.NativeTable.layout.eval cert.site.constructor.category) v k)) ∧
      guest.isEmpty = !(anyMatch (p.presentation.rewrites.filter (Control.LocalStrategy.candidateAt head)) t) := by
  intro t o target guest
  have sourceMem (r) (mem : r ∈ p.presentation.rewrites) (b) (ok : b ∈ matchRule r t) : r ∈ cert.hits.map Hit.source := by
    rw [cert.original]; exact List.mem_filter.mpr ⟨mem,EvaluationLocalWords.ValueRoots.matched_candidate ok⟩
  have targetMem (r) (mem : r ∈ table.rows) (b) (ok : b ∈ matchRule r (state o t k)) :
      r ∈ cert.hits.map (fun h => h.physical.row) := by
    rw [cert.physical]; exact List.mem_filter.mpr ⟨mem,EvaluationLocalWords.ValueRoots.matched_candidate ok⟩
  have src : guest = edges (cert.hits.map Hit.source) (fun r => some r.name) t := by
    rw [show guest = edges p.presentation.rewrites (fun r => some r.name) t from scanEvents_exact _ _ _ _ (by
      intro r mem b ok
      obtain ⟨h,_,rfl⟩ := List.mem_map.mp (sourceMem r mem b ok); exact h.unconditional)]
    rw [cert.original]
    exact (filter_edges _ _ _ _ (fun r _ b h => EvaluationLocalWords.ValueRoots.matched_candidate h)).symm
  have tgt : scanEvents target (SymbolicTransfer.guestTag p.presentation) (state o t k) =
      edges (cert.hits.map (fun h => h.physical.row)) (SymbolicTransfer.guestTag p.presentation) (state o t k) := by
    change scanEvents target _ (.apply o [t,k]) = _
    rw [scanEvents_exact target _ o [t,k] (by
      intro r mem b ok
      obtain ⟨h,_,rfl⟩ := List.mem_map.mp (targetMem r mem b ok); exact h.physical.unconditional),cert.physical]
    exact (filter_edges _ _ _ _ (fun r _ b h => EvaluationLocalWords.ValueRoots.matched_candidate h)).symm
  rw [src,tgt,←cert.original]
  refine ⟨?_,by_hits _ _⟩
  simp only [edges,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro h member
  have occurs : h.source ∈ p.presentation.rewrites := (List.mem_filter.mp (cert.original ▸ List.mem_map_of_mem member)).1
  have named := List.mem_map_of_mem (f := RewriteRule.name) occurs
  dsimp only [o]
  simp [h.physical_menu,SymbolicTransfer.guestTag,h.name_eq,named,List.map_map,Function.comp_def]

/-- At each completed root, every physical run reaches the correct branch
after finitely many forced transfers. Its successful menu is read by
`Installed.menu` and its negative branch returns the original term. -/
theorem Installed.settles {p mode head table} (cert : Installed p mode head table) (xs : List Pattern)
    (arity : xs.length = cert.site.constructor.params.length)
    (typed : Object (Wire.signature p.presentation) cert.site.constructor.category (.apply head xs))
    (k : Pattern) (rel : Engine.RelationEnv) :
    let t := Pattern.apply head xs
    let guest := scanEvents p.presentation (fun r => some r.name) t
    ∃ n, Forced p.presentation {p.presentation with rewrites := table.rows} rel n (state cert.site.stage t k)
      (if guest.isEmpty then state (EvaluationStructuralValues.NativeTable.layout.ret cert.site.constructor.category) t k else state ("CekOffer_" ++ head) t k) := by
  intro t guest
  have path := cert.chain.settles cert.cmp xs arity typed (Wire.conforming cert.constructors typed) k rel
  have absent := (cert.menu xs k).2
  change guest.isEmpty = _ at absent
  rw [absent]
  cases check : anyMatch (p.presentation.rewrites.filter (Control.LocalStrategy.candidateAt head)) (.apply head xs) <;>
    simpa [t,check] using path

/-- Realization and readback of the authored terminal instruction. A
returned operand is required only at the declared positions. The interval
hides no source-named firing and the offered list pairs source witnesses
with target successors position by position. -/
theorem Installed.offer {p mode head table} (cert : Installed p mode head table) (xs : List Pattern)
    (arity : xs.length = cert.site.constructor.params.length)
    (typed : Object (Wire.signature p.presentation) cert.site.constructor.category (.apply head xs))
    (returned : ∀ i ∈ cert.site.fields, ∃ v, xs[i]? = some v ∧ p.interface.accepts mode v = true)
    (k : Pattern) (rel : Engine.RelationEnv) :
    let t := Pattern.apply head xs
    let l := {p.presentation with rewrites := table.rows}
    let start := state cert.site.stage t k
    let yes := state ("CekOffer_" ++ head) t k
    let sort := cert.site.constructor.category
    match Control.LocalStrategy.inspect p.interface mode t [.root] with
    | .value => ∃ n, Forced p.presentation l rel n start (state (EvaluationStructuralValues.NativeTable.layout.ret sort) t k)
    | .root e es => (∃ n, Forced p.presentation l rel n start yes) ∧
        List.Forall₂ (NativeRootFallback.Delivers p.presentation (EvaluationStructuralValues.NativeTable.layout.eval sort) k)
          (e::es) (scanEvents l (SymbolicTransfer.guestTag p.presentation) yes)
    | _ => False := by
  intro t l start yes sort
  have terminal := cert.settles xs arity typed k rel
  let f := label p.presentation (fun r => some r.name)
  have unconditional : ∀ r ∈ p.presentation.rewrites, ∀ b ∈ matchRule r t, r.premises = [] := by
    intro r belongs b matched
    have member : r ∈ p.presentation.rewrites.filter (Control.LocalStrategy.candidateAt head) :=
      List.mem_filter.mpr ⟨belongs, EvaluationLocalWords.ValueRoots.matched_candidate matched⟩
    rw [← cert.original] at member
    obtain ⟨hit, _, rfl⟩ := List.mem_map.mp member
    exact hit.unconditional
  have roots : p.interface.roots t =
      EvaluationPremiseMachine.run (EvaluationPremiseMachine.table p.presentation) t :=
    EvaluationLocalWords.RootScan.run_eq_of_unconditional _ _ unconditional
  have decoded : scanEvents p.presentation (fun r => some r.name) t = (p.interface.roots t).filterMap f :=
    (congrArg (fun scan => scan.filterMap f) roots).symm
  change ∃ n, Forced p.presentation l rel n start
    (if (scanEvents p.presentation (fun r => some r.name) t).isEmpty then _ else _) at terminal
  rw [decoded] at terminal
  have closed_ : p.interface.closed t = true := rfl
  have ready := cert.site.ready xs returned
  change p.interface.accepts mode t = true at ready
  cases h : p.interface.roots t with
  | nil =>
    simp only [Control.LocalStrategy.inspect,h,closed_,ite_true,ready]
    simpa [h] using terminal
  | cons e es =>
    simp only [Control.LocalStrategy.inspect,h]
    have labels := deliver_list p t (EvaluationStructuralValues.NativeTable.layout.eval sort) k (e::es) (fun _ x => h ▸ x)
    have nonempty : ((e::es).filterMap f).isEmpty = false := by
      obtain ⟨i,b,ps,r,form,found⟩ := root_label p t e (h ▸ List.mem_cons_self)
      obtain ⟨w,u⟩ := e
      simp only at form; subst w
      simp [f,label,found]
    refine ⟨by simpa [h,nonempty] using terminal,?_⟩
    rw [(cert.menu xs k).1]
    change List.Forall₂ _ _ ((scanEvents p.presentation (fun r => some r.name) t).map _)
    rw [decoded,h]; exact labels


end Mettapedia.GSLT.Compilation.ConstructorEquality.Probe
