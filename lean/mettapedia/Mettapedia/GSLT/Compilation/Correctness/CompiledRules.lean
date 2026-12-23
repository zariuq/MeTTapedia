module

public import Mettapedia.GSLT.Compilation.Correctness.RuleSearch
public import Mettapedia.GSLT.Compilation.Correctness.ContextualMovement

/-!
# The finite rule program of a source theory

`Program.compile` lists the rules of a source theory:

* one for each site of the source. A site that states an inference or a
  movement has the variables of its declaration, and a rule that only
  licenses a position has the claim at that position.
* two for each provider: a step at its declared position, and an answer
  from its table.
* seven that belong to every source: a claim of the local assumptions,
  two different constants, a chain of equations, a chain of steps, a
  path between equal ends, another display of the same instance, and
  replacement of equals below a constructor.

The program contains no proofs and no table of derivable claims. Its
size is a linear function of the size of the source. A claim is
derivable in the source theory exactly when the fair run of this
program answers it after some number of steps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.LanguageDef
open ModuleSource
open DependentJudgments
open Motion (Query Citation activate)
open RuleSearch (Rule)

variable (P : Program)

section Labels

/-- An instance of a declaration, used at its own ends or between two
chains of equations. -/
def useOf (between : Option (PathConversion.Use (Query P.root))) (t : Motion.Ticket P.root)
    (premises : List P.Claim) : P.Label :=
  .inl (.inl (match between with | none => .inl t | some u => .inr (u,t)),premises)

/-- The proofs of the side conditions of an instance. -/
abbrev Proofs (c : Citation P.root) := Receipts (activate P.root c).obligations.checks

def proofsOf (c : Citation P.root) : Enumeration (P.Proofs c) :=
  Listing.receipts (activate P.root c).obligations.checks

abbrev premiseLists : Enumeration (List P.Claim) := P.code.claims.lists

abbrev numerals : Enumeration Nat := .encodable Nat

/-- A context with the assumptions made in it. -/
abbrev LocalScope := Σ n, Context n × List (Call P.root.judgments n)

def localScopes : Enumeration P.LocalScope :=
  numerals.sigma fun n => (Listing.contexts n).product (Listing.calls P.root.judgments n).lists

end Labels

section Sites

/-- A scope and one term for each variable of the declaration. -/
abbrev Instantiation (i : P.root.Index) := Σ Γ : P.LocalScope, Assignment (P.root.atIndex i).size Γ.1

def Instantiation.citation {P : Program} {i : P.root.Index} (c : P.Instantiation i) : Citation P.root :=
  .site i c.1.2.1 c.1.2.2 c.2

def instantiations (i : P.root.Index) : Enumeration (P.Instantiation i) :=
  P.localScopes.sigma fun Γ => Listing.assignments (P.root.atIndex i).size Γ.1

/-- The rule of a declared inference or movement. -/
def declaredRule (i : P.root.Index) : Rule P.Claim :=
  .part P.read ((Motion.Listing.transports P.root).options.product
      (((P.instantiations i).sigma fun c => P.proofsOf c.citation).product P.premiseLists))
    fun (between,⟨c,h⟩,ps) => P.useOf between ⟨c.citation,h⟩ ps

/-- The positions of the source that a rule licenses for one step. -/
def positions : List (Fin P.source.sites.length) :=
  (List.finRange _).filter fun j => (position (P.source.sites.get j)).isSome

/-- One step at a licensed position or at the position of a provider,
used at its own ends or between two chains of equations. -/
def positionRule (k : Key) : Rule P.Claim :=
  .part P.read (P.code.claims.product (P.premiseLists.product (P.code.claims.product P.premiseLists)))
    fun v => .inr (.inl (k,v))

/-- An answer from the table of a provider. -/
def providerRule (j : Fin P.services.length) : Rule P.Claim :=
  .part P.read (numerals.product P.premiseLists)
    fun (row,ps) => .inr (.inr (.inl (.inr (j.val,row,ps))))

end Sites

section Fixed

/-- A claim of the local assumptions. -/
def assumptionRule : Rule P.Claim :=
  .part P.read ((P.localScopes.sigma fun Γ => .encodable (Fin Γ.2.2.length)).sigma
      fun c => P.proofsOf (.assumption c.1.2.1 c.1.2.2 c.2))
    fun ⟨_,h⟩ => P.useOf none ⟨_,h⟩ []

/-- Two different constants, or a name that does not occur. -/
def separationRule : Rule P.Claim :=
  .part P.read ((Motion.Listing.requests P.root).sigma fun q => P.proofsOf (.structural q))
    fun ⟨_,h⟩ => P.useOf none ⟨_,h⟩ []

/-- The ends of a chain of equations are equal. -/
def equationRule : Rule P.Claim :=
  .part P.read (((P.localScopes.sigma fun Γ => (Motion.Listing.triples Γ.1).product
      (Motion.Listing.chains P.root)).sigma
        fun c => P.proofsOf (.conversion c.1.2.1 c.1.2.2 c.2.1.1 c.2.1.2.1 c.2.1.2.2 c.2.2)).product
          P.premiseLists)
    fun (⟨_,h⟩,ps) => P.useOf none ⟨_,h⟩ ps

/-- The ends of a chain of steps are joined by a path. -/
def pathRule : Rule P.Claim :=
  .part P.read P.premiseLists fun ps => .inl (.inr (ps.map Subtype.val),ps)

/-- Equal points are joined by a path. -/
def equalityRule : Rule P.Claim :=
  .part P.read P.code.claims fun law => .inr (.inr (.inl (.inl law)))

/-- Another display of the same instance. -/
def displayRule : Rule P.Claim :=
  .part P.read (numerals.product P.code.claims)
    fun (fuel,original) => .inr (.inr (.inr (.inl fuel,original)))

/-- Replacement of equals in one field of a constructor. -/
def congruenceRule : Rule P.Claim :=
  .part P.read (numerals.product P.code.claims)
    fun (field,inner) => .inr (.inr (.inr (.inr field,inner)))

end Fixed

/-- The rules of the source theory, in the order of the source. -/
def compile : List (Rule P.Claim) :=
  (List.finRange P.root.source.sites.length).map P.declaredRule ++
  P.positions.map (fun j => P.positionRule (.inl j.val)) ++
  (List.finRange P.services.length).map (fun j => P.positionRule (.inr j.val)) ++
  (List.finRange P.services.length).map P.providerRule ++
  [P.assumptionRule,P.separationRule,P.equationRule,P.pathRule,P.equalityRule,P.displayRule,P.congruenceRule]

private theorem count_get {α : Type} (xs : List α) (p : α → Bool) :
    ((List.finRange xs.length).filter fun j => p (xs.get j)).length = (xs.filter p).length := by
  conv_rhs => rw [← List.map_get_finRange xs]
  rw [List.filter_map,List.length_map]
  rfl

/-- One rule for each site of the source, two for each provider and
seven fixed rules. -/
theorem compile_length :
    P.compile.length = P.source.sites.length + 2 * P.services.length + 7 := by
  have sites : P.root.source.sites.length =
      (P.source.sites.filter fun r => (position r).isNone).length := by
    rw [P.selected]; rfl
  have split : P.source.sites.length = (P.source.sites.filter fun r => (position r).isNone).length +
      (P.source.sites.filter fun r => (position r).isSome).length := by
    rw [List.length_eq_length_filter_add (fun r => (position r).isNone)]
    congr 2
    exact List.filter_congr fun r _ => by cases position r <;> rfl
  have positions : P.positions.length =
      (P.source.sites.filter fun r => (position r).isSome).length :=
    count_get P.source.sites fun r => (position r).isSome
  simp only [compile,List.length_append,List.length_map,List.length_finRange,List.length_cons,
    List.length_nil,positions]
  omega

section Reading

variable {P}

private theorem calls_sequence (T : Motion.Theory) (qs : List (Query T)) :
    Motion.Consequences.calls T (PathPremises.sequence qs) = some qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [PathPremises.sequence,Motion.Consequences.calls,ih]

private theorem calls_body (T : Motion.Theory) (t : Motion.Ticket T) :
    Motion.Consequences.calls T (Motion.body T (activate T t.citation).obligations t.evidence) =
      if replay T.entry _ t.evidence then some (activate T t.citation).obligations.children
      else none := by
  simp only [Motion.body,Motion.Consequences.calls,calls_sequence]
  rfl

/-- A citation is read when its declaration permits it, the request is
its conclusion, the evidence proves its side conditions and the listed
claims are its premises. -/
theorem useOf_iff {x : P.Claim} {t : Motion.Ticket P.root} {qs ps : List P.Claim} :
    P.read x (P.useOf none t qs) = some ps ↔
      ps = qs ∧ PathPremises.path Motion.observe x.val = none ∧
      Motion.permitted P.root t.citation ∧ x.val = (activate P.root t.citation).result ∧
      replay P.root.entry _ t.evidence ∧
      (activate P.root t.citation).obligations.children = qs.map Subtype.val := by
  change Movement.read P.root x (.inl (.inl t),qs) = some ps ↔ _
  cases other : PathPremises.path Motion.observe x.val with
  | some ends =>
    simp [Movement.read,AuthoredMotion.Native.children,AuthoredMotion.Native.reader,
      PathPremises.reader,other]
  | none =>
    simp only [Movement.read,AuthoredMotion.Native.children,AuthoredMotion.Native.reader,
      PathPremises.reader,other,Motion.source,PathConversion.reader,Motion.reader]
    by_cases ok : Motion.permitted P.root t.citation ∧ x.val = (activate P.root t.citation).result
    · rw [ite_eq_left ok]
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,calls_body]
      cases replay P.root.entry _ t.evidence <;> simp [ok,eq_comm,and_comm]
    · rw [ite_eq_right ok]
      simpa using fun _ h h' => (ok ⟨h,h'⟩).elim

/-- An instance between two chains of equations is an instance of a
declared site: the other citations never conclude a step. -/
private theorem center_site {x : P.Claim} {u : PathConversion.Use (Query P.root)}
    {t : Motion.Ticket P.root} {qs ps : List P.Claim}
    (reads : P.read x (P.useOf (some u) t qs) = some ps) :
    ∃ i, ∃ c : P.Instantiation i, t.citation = c.citation := by
  change Movement.read P.root x (.inl (.inr (u,t)),qs) = some ps at reads
  have found : ((AuthoredMotion.Native.reader P.root).clause x.val (.inl (.inr (u,t)))).isSome := by
    by_contra absent
    have none := Option.not_isSome_iff_eq_none.mp absent
    simp [Movement.read,AuthoredMotion.Native.children,none] at reads
  have ends : PathConversion.aligned Motion.observe x.val u ∧
      Motion.permitted P.root t.citation ∧ u.center = (activate P.root t.citation).result := by
    simp only [AuthoredMotion.Native.reader,PathPremises.reader,Motion.source,
      PathConversion.reader,Motion.reader] at found
    split at found
    · contradiction
    · split at found
      · split at found
        · rename_i aligned permitted
          exact ⟨aligned,permitted⟩
        · contradiction
      · contradiction
  have step : (PathPremises.step Motion.observe (activate P.root t.citation).result).isSome := by
    rw [← ends.2.2]
    by_contra absent
    have none := Option.not_isSome_iff_eq_none.mp absent
    have aligned := ends.1
    simp [PathConversion.aligned,none] at aligned
  obtain ⟨c,h⟩ := t
  cases c with
  | @site i n Γ hs σ => exact ⟨i,⟨⟨n,Γ,hs⟩,σ⟩,rfl⟩
  | assumption | conversion => cases step
  | structural q =>
    rcases q with ⟨n,Γ,hs,goal⟩
    cases goal with
    | step => cases ends.2.1
    | _ => cases step

private theorem premises_nil {x : P.Claim} {t : Motion.Ticket P.root} {qs ps : List P.Claim}
    (reads : P.read x (P.useOf none t qs) = some ps)
    (closed : (activate P.root t.citation).obligations.children = []) : qs = [] :=
  List.map_eq_nil_iff.mp ((useOf_iff.mp reads).2.2.2.2.2.symm.trans closed)

private theorem links_eq {x : P.Claim} {links : List (Query P.root)} {qs ps : List P.Claim}
    (reads : P.read x (.inl (.inr links,qs)) = some ps) : links = qs.map Subtype.val := by
  change Movement.read P.root x (.inr links,qs) = some ps at reads
  simp only [Movement.read,AuthoredMotion.Native.children,AuthoredMotion.Native.reader,
    PathPremises.reader] at reads
  by_cases ok : PathPremises.checks Motion.observe x.val links
  · simp only [ok,ite_true,Option.bind_eq_bind,Option.bind_some,calls_sequence,
      Option.pure_def,Option.map_some] at reads
    split at reads
    · rename_i same; exact Option.some.inj same
    · contradiction
  · simp [ok] at reads

variable (P) in
/-- The compiled rules read exactly the instances of the source theory. -/
theorem compile_reads (x : P.Claim) (ps : List P.Claim) :
    (∃ r ∈ P.compile, ∃ a, r.read x a = some ps) ↔ ∃ label, P.read x label = some ps := by
  constructor
  · rintro ⟨r,mem,a,reads⟩
    simp only [compile,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with (((⟨i,_,rfl⟩ | ⟨j,_,rfl⟩) | ⟨j,_,rfl⟩) | ⟨j,_,rfl⟩) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals exact Rule.part_reads reads
  · rintro ⟨label,reads⟩
    rcases label with ⟨(t | links),qs⟩ | use
    · rcases t with ⟨c,h⟩ | ⟨u,t⟩
      · cases c with
        | @site i n Γ hs σ =>
          exact ⟨P.declaredRule i,by simp [compile],(none,⟨⟨⟨n,Γ,hs⟩,σ⟩,h⟩,qs),reads⟩
        | @assumption n Γ hs j =>
          obtain rfl := premises_nil reads rfl
          exact ⟨P.assumptionRule,by simp [compile],⟨⟨⟨n,Γ,hs⟩,j⟩,h⟩,reads⟩
        | structural q =>
          obtain rfl := premises_nil reads rfl
          exact ⟨P.separationRule,by simp [compile],⟨q,h⟩,reads⟩
        | @conversion n Γ hs a y z chain =>
          exact ⟨P.equationRule,by simp [compile],(⟨⟨⟨n,Γ,hs⟩,(a,y,z),chain⟩,h⟩,qs),reads⟩
      · obtain ⟨i,c,at_site⟩ := center_site reads
        obtain ⟨_,h⟩ := t
        cases at_site
        exact ⟨P.declaredRule i,by simp [compile],(some u,⟨c,h⟩,qs),reads⟩
    · obtain rfl := links_eq reads
      exact ⟨P.pathRule,by simp [compile],qs,reads⟩
    · rcases use with ⟨k,v⟩ | ((law | ⟨j,row,qs⟩) | ⟨(fuel | field),original⟩)
      · have allowed : P.permits x (k,v) := by
          by_contra absent
          simp [read,allows,absent] at reads
        obtain ⟨center,before,inner,after⟩ := v
        have child := P.central allowed
        rcases k with j | j
        · obtain ⟨r,p,at_j,port,_⟩ := P.at_position child
          obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp at_j
          refine ⟨P.positionRule (.inl j),?_,(center,before,inner,after),reads⟩
          simp only [compile,List.mem_append,List.mem_map]
          exact .inl (.inl (.inl (.inr ⟨⟨j,inside⟩,by simp [positions,port],rfl⟩)))
        · obtain ⟨service,at_j,_⟩ := Option.bind_eq_some_iff.mp child
          obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp at_j
          refine ⟨P.positionRule (.inr j),?_,(center,before,inner,after),reads⟩
          simp only [compile,List.mem_append,List.mem_map]
          exact .inl (.inl (.inr ⟨⟨j,inside⟩,List.mem_finRange _,rfl⟩))
      · exact ⟨P.equalityRule,by simp [compile],law,reads⟩
      · have allowed : P.grants x (.inr (.inl (.inr (j,row,qs)))) := by
          by_contra absent
          simp [read,absent] at reads
        obtain ⟨service,at_j,_⟩ := (P.provider_iff .modulo x j row qs).mp allowed
        obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp at_j
        exact ⟨P.providerRule ⟨j,inside⟩,by simp [compile],(row,qs),reads⟩
      · exact ⟨P.displayRule,by simp [compile],(fuel,original),reads⟩
      · exact ⟨P.congruenceRule,by simp [compile],(field,original),reads⟩

end Reading

/-- The compiled program. It has as many sites as the list has rules. -/
def compiled : RuleSearch.Program P.Claim := .ofList P.compile

instance : Finite P.compiled.Site := inferInstanceAs (Finite (Fin P.compile.length))

theorem compiled_iff (x : P.Claim) (ps : List P.Claim) :
    P.compiled.system.rule x ps ↔ P.system.rule x ps :=
  (RuleSearch.Program.ofList_rule P.compile x ps).trans
    ((P.compile_reads x ps).trans (P.presents x ps).symm)

/-- A claim is derivable in the source theory exactly when some number
of steps of the fair run of its compiled program answers it. -/
theorem compiled_search (x : P.Claim) : (∃ n, P.compiled.search x n) ↔ P.system.Holds x :=
  P.compiled.search_theory P.compiled_iff x

/-- The compiled program runs on the higher-order Transform machine, in
any frame, and returns the same answers there. -/
theorem compiled_executes {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) (x : P.Claim) :
    CallFirings.Live.Answers P.compiled.entry X a prior x () ↔ P.system.Holds x :=
  (P.compiled.executes X a prior x).symm.trans (P.compiled_search x)

#print axioms compile_length
#print axioms compile_reads
#print axioms compiled_search
#print axioms compiled_executes

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
