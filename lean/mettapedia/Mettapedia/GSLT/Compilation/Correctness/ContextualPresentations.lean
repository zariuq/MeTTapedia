module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualInd

/-!
# From checked readings and generator proofs to a filtered compilation

Keep the selected parser certificate and the supplied services and notation.
On each generating edge give the action on typed sequents and a checked
open image of each rule instance. The edge can use any number of target
rules, including none. Identity and composition are checked on sequents.
The induced diagram and its common receiving execution follow from these data.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Control.ListedStageRoutes (listed)
open DependentJudgments
open RuleExecution

/-- A submitted parse has an identity even when a grammar has several
readings of the same words. -/
structure Submission where
  source : Source
  parse : ModuleGrammar.Reader.Parse
  proposal : ∀ t : Motion.Theory, Option (Receipts t.declarations)
  stage : Installation
  checked : Installation.submit source parse proposal = .ok stage

namespace Submission

variable (s : Submission)

abbrev program := s.stage.program
abbrev language : Language := s.stage
abbrev Claim := s.program.Claim

theorem provenance :
    (∃ docs, s.source.parser.fileTrees s.source.input s.parse = some docs ∧
      s.source.pick.declarations docs = .ok s.program.source ∧
      Motion.compile (contractions s.program.source) s.source.pick.advice = .ok s.program.root ∧
      s.source.pick.services s.program.root = .ok s.program.services) ∧
    ∃ h, s.proposal s.program.root = some h ∧ s.program.accepts h :=
  (Installation.submitted _ _ _ s.checked).2

/-- The fair search also visits this particular parse. Its formation
code may differ from the original proposal. -/
theorem revisit : ∃ n, Installation.check s.source s.parse n = some s.stage := by
  obtain ⟨same,⟨docs,parsed,issued⟩,_⟩ := Installation.submitted _ _ _ s.checked
  obtain ⟨n,ok⟩ := (s.source.pick.offer_iff docs s.program).mpr ⟨issued,s.stage.layout,s.stage.formed⟩
  have seen : s.source.trial s.parse n = some s.program := by
    simp [Source.trial,ModuleGrammar.Reader.interpret,parsed,ok]
  refine ⟨n,?_⟩
  unfold Installation.check
  split
  · rename_i h; rw [seen] at h; contradiction
  · rename_i p h
    cases Option.some.inj (h.symm.trans seen)
    cases s with
    | mk input parser get stage accepted =>
      cases stage
      dsimp at same
      cases same
      rfl

end Submission

/-- The check is per open instance. Universality over all instances
is a mathematical obligation, even when every individual check is finite. -/
def Images (s t : Submission) (f : s.Claim → t.Claim) :=
  ∀ x l ps, s.program.read x l = some ps →
    ∃ w, accepts t.program.system t.program.read (ps.map f) (f x) w

theorem images_iff (s t : Submission) (f : s.Claim → t.Claim) :
    Images s t f ↔ ∃ h : s.language ⟶ t.language, (systems.map h).map = f := by
  rw [Language.interpretation]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro l
  apply forall_congr'
  intro ps
  apply imp_congr_right
  intro _
  rw [exists_comm (α := Nat)]
  exact exists_congr fun w => (t.program.code.issued (ps.map f, f x) w).symm

/-- The arrow computes by the given map, so obtaining its action on
a sequent never performs a search for the realizing proofs. -/
def arrow {s t : Submission} (f : s.Claim → t.Claim) (ok : Images s t f) :
    s.language ⟶ t.language :=
  InducedCategory.homMk (InferenceTheory.Translation.ofRules f (by
    intro x ps rule
    obtain ⟨l,read⟩ := (s.program.presents x ps).mp rule
    exact (accepts_iff _ _ t.program.presents ..).mp (ok x l ps read)))


namespace Service

/-- A table extension preserves every old occurrence at its old
ordinal. Other providers may be moved but keep their operation. -/
inductive Included : Service → Service → Prop where
  | same (s : Service) : Included s s
  | append (name types rows more) :
      Included ⟨name,.table types rows⟩ ⟨name,.table types (rows ++ more)⟩

theorem Included.child_eq {v w : Service} (h : Included v w)
    (T : Motion.Theory) (q : Motion.Query T) : w.child T q = v.child T q := by
  cases h with
  | same => rfl
  | append => cases q with | mk _ _ _ g => cases g <;> rfl

theorem Included.supports {v w : Service} (h : Included v w)
    {T : Motion.Theory} {q : Motion.Query T} {j : Nat} {ps : List (Motion.Query T)}
    (ok : v.supports T q j ps) : w.supports T q j ps := by
  cases h with
  | same => exact ok
  | append name ts rows more =>
    rcases q with ⟨n,Γ,hs,g⟩
    cases g with
    | judgment c =>
      obtain ⟨head,types,row,seen,typed,fields⟩ := (supports_table ..).mp ok
      refine (supports_table ..).mpr ⟨head,types,row,?_,typed,fields⟩
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp seen).choose]
      exact seen
    | _ => simp [Service.supports,picks] at ok

end Service

namespace Program

variable (p : Program) (services : List Service) (address : Nat → Nat)

/-- Reordering providers changes the position of a proof label. Rules
and context sites are untouched. -/
def readdress : p.Label → ({p with services} : Program).Label
  | .inr (.inl (.inr i,data)) => .inr (.inl (.inr (address i),data))
  | .inr (.inr (.inl (.inr (i,j)))) => .inr (.inr (.inl (.inr (address i,j))))
  | l => l

def routes :=
  ∀ i v, p.services[i]? = some v → services[address i]? = some v

def includes :=
  ∀ i v, p.services[i]? = some v → ∃ w, services[address i]? = some w ∧ v.Included w

theorem read_after_inclusion (stable : p.includes services address)
    (x : p.Claim) (l : p.Label) (ps : List p.Claim)
    (read : p.read x l = some ps) :
    ({p with services} : Program).read x (p.readdress services address l) = some ps := by
  rcases l with h | (⟨(_|i),z,left,y,right⟩ | extra)
  · exact read
  · exact read
  · rw [Program.read] at read
    split at read
    · rename_i ok
      have childOk := p.central ok
      obtain ⟨v,seen,at_v⟩ := Option.bind_eq_some_iff.mp childOk
      obtain ⟨w,here,same⟩ := stable i _ seen
      have now : ({p with services} : Program).child (.inr (address i)) z.val = some y.val :=
        Option.bind_eq_some_iff.mpr ⟨w,here,(same.child_eq ..).trans at_v⟩
      have allowed : ({p with services} : Program).grants x (.inl (.inr (address i),z,left,y,right)) := by
        simp only [grants,allows,permits,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
        exact ⟨now,ok.2⟩
      rw [readdress,Program.read,ite_eq_left allowed]
      exact read
    · contradiction
  · rcases extra with (law | ⟨i,j,conversions⟩) | pair
    · rw [Program.read] at read
      split at read
      · rename_i ok
        let now := ({p with services} : Program)
        have allowed : now.grants x (.inr (.inl (.inl law))) :=
          (now.conversion_iff .modulo x law).mpr ((p.conversion_iff .modulo x law).mp ok)
        change now.read x (.inr (.inr (.inl (.inl law)))) = some ps
        rw [Program.read,ite_eq_left allowed]
        exact read
      · contradiction
    · rw [Program.read] at read
      split at read
      · rename_i ok
        obtain ⟨s,seen,pick⟩ := (p.provider_iff .modulo x i j conversions).mp ok
        let now := ({p with services} : Program)
        obtain ⟨t,here,kept⟩ := stable i _ seen
        have allowed := (now.provider_iff .modulo x (address i) j conversions).mpr
          ⟨t,here,kept.supports pick⟩
        rw [readdress,Program.read,ite_eq_left allowed]
        exact read
      · contradiction
    · rcases pair with ⟨(_|_),_⟩ <;> exact read

theorem read_after (stable : p.routes services address) (x : p.Claim) (l : p.Label) (ps : List p.Claim)
    (read : p.read x l = some ps) :
    ({p with services} : Program).read x (p.readdress services address l) = some ps :=
  p.read_after_inclusion services address
    (fun i v h => ⟨v,stable i v h,.same v⟩) x l ps read

end Program

/-- An offered vocabulary must pass the same declaration and authority
checks as a directly installed program. -/
structure Offer (s : Submission) where
  providers : Motion.Theory → LbnfDecode.Decode (List Service)
  services : List Service
  offered : ({s.source.pick with providers} : Selection).services s.program.root = .ok services
  valid : ({s.program with services} : Program).validLayout

namespace Offer

variable {s : Submission} (r : Offer s)

def check (s : Submission) (offer : Motion.Theory → LbnfDecode.Decode (List Service)) :
    LbnfDecode.Decode (Offer s) := do
  match chosen : ({s.source.pick with providers := offer} : Selection).services s.program.root with
  | .error msg => throw msg
  | .ok services =>
    if h : ({s.program with services} : Program).validLayout then return ⟨offer,services,chosen,h⟩
    else throw "invalid provider layout"

def source : Source := {s.source with pick := {s.source.pick with providers := r.providers}}

def program := {s.program with services := r.services}

theorem changed {docs} (installed : s.source.pick.Provides docs s.program) :
    r.source.pick.Provides docs r.program := ⟨installed.1, installed.2.1, r.offered⟩

def stage : Installation where
  source := r.source
  program := r.program
  layout := r.valid
  formed := s.stage.formed
  original := by
    obtain ⟨docs,parsed,issued⟩ := s.provenance.1
    exact ⟨docs,(s.source.parser.fileTrees_iff ..).mp ⟨s.parse,parsed⟩,r.changed issued⟩

theorem installed : Installation.submit r.source s.parse s.proposal = .ok r.stage := by
  obtain ⟨⟨docs,parsed,provided⟩,h,given,seen⟩ := s.provenance
  rw [Installation.submit_eq r.source s.parse docs parsed]
  have ready := (r.source.pick.read_iff ..).mpr (r.changed provided)
  unfold Installation.submitParsed
  split
  · rename_i bad
    rw [ready] at bad
    contradiction
  · rename_i p ok
    cases Except.ok.inj (ok.symm.trans ready)
    have found : s.proposal r.program.root = some h := given
    have accepted : r.program.accepts h := by
      exact Bool.and_eq_true_iff.mpr ⟨r.valid,(Bool.and_eq_true_iff.mp seen).2⟩
    split
    · rename_i evidence yes
      cases Option.some.inj (yes.symm.trans found)
      split
      · rfl
      · contradiction
    · rename_i missing
      exact False.elim (missing h found)

def submission : Submission := ⟨r.source,s.parse,s.proposal,r.stage,r.installed⟩

/-- Changing the rows of an offer does not require checking every
rule of the language again. The provider inclusion suffices. -/
theorem larger (t : Offer s) (address : Nat → Nat)
    (stable : r.program.includes t.services address) :
    Images r.submission t.submission id := by
  intro x l ps read
  apply (accepts_iff _ _ t.program.presents ..).mpr
  apply InferenceTheory.Derives.infer ((t.program.presents _ _).mpr
    ⟨_,r.program.read_after_inclusion t.services address stable x l ps read⟩)
  intro z original
  exact .hyp (List.mem_map_of_mem original)

theorem images (address : Nat → Nat) (stable : s.program.routes r.services address) :
    Images s r.submission id := by
  intro x l ps read
  apply (accepts_iff _ _ r.program.presents ..).mpr
  apply InferenceTheory.Derives.infer ((r.program.presents _ _).mpr
    ⟨_,s.program.read_after r.services address stable x l ps read⟩)
  intro z original
  exact .hyp (List.mem_map_of_mem original)

end Offer

variable {J : Type} [SmallCategory J] [DecidableEq J]

/-- Supply term-level maps on the path category. Only the listed
generators require rule images. Only declared path equations require
pointwise agreement. -/
structure Actions (P : PresentedRoutes.Presentation J) where
  input : J → Submission
  act : {i j : J} → (i ⟶ j) → (input i).Claim → (input j).Claim
  unit : ∀ (i : J) x, act (𝟙 i) x = x
  join : ∀ {i j k : J} (u : i ⟶ j) (v : j ⟶ k) x, act (u ≫ v) x = act v (act u x)
  images : ∀ {i j} (u : i ⟶ j), listed P.arrows u → Images (input i) (input j) (act u)
  agree : ∀ {i j} (u v : i ⟶ j), P.relation u v → ∀ x, act u x = act v x

namespace Actions

variable {P : PresentedRoutes.Presentation J} (s : Actions P) (free : P.Free)

include free in
theorem all_images {i j : J} (u : i ⟶ j) : Images (s.input i) (s.input j) (s.act u) := by
  induction free.generated u with
  | of u h => exact s.images u h
  | id =>
    apply (images_iff ..).mpr
    exact ⟨𝟙 _,funext fun x => (s.unit _ x).symm⟩
  | comp_of u v _ hv hu =>
    apply (images_iff ..).mpr
    let a := arrow (s.act u) hu
    let b := arrow (s.act v) (s.images v hv)
    exact ⟨a ≫ b,funext fun x => (s.join u v x).symm⟩

def diagram : J ⥤ Language where
  obj i := (s.input i).language
  map u := arrow (s.act u) (s.all_images free u)
  map_id i := by
    apply InducedCategory.hom_ext
    apply InferenceTheory.Translation.ext
    exact funext (s.unit i)
  map_comp u v := by
    apply InducedCategory.hom_ext
    apply InferenceTheory.Translation.ext
    exact funext (s.join u v)

theorem respects : P.Respects (s.diagram free) := by
  intro i j u v h
  apply InducedCategory.hom_ext
  apply InferenceTheory.Translation.ext
  exact funext (s.agree u v h)

end Actions

/-- The selected parser witness, original input, provider table and
formation proposal are recoverable at a receiving program. Re-checking
never has to substitute a different parse of an ambiguous file. -/
structure Submission.Witnessed (s : Submission) : Prop where
  reading : ∃ docs, s.source.parser.fileTrees s.source.input s.parse = some docs ∧
    s.source.pick.Provides docs s.program
  formation : ∃ h, s.proposal s.program.root = some h ∧ s.program.accepts h
  listed : ∃ n, Installation.check s.source s.parse n = some s.stage

theorem Submission.witnessed (r : Submission) : r.Witnessed :=
  ⟨r.provenance.1,r.provenance.2,r.revisit⟩

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

namespace Actions

variable {P : PresentedRoutes.Presentation J} (s : Actions P) (free : P.Free)
    (certs : P.Supported) (sites : List J) (ne : sites ≠ []) (links : List Nat)
    {V : Type} {m : Nat} (src : V → sites.toFinset)
    (claim : ∀ v, (s.input (src v).val).Claim)
    (hs : Fin m → List V) (goals : Fin m → V)

/-- A finite family of open questions is derivable at the limit iff
the compiler produces a packet. This is equivalent to one execution
with the actual selected source at a single certified receiver. -/
theorem correspondence (inside : P.Inside sites.toFinset links) :
    let F := s.diagram free
    let D := (P.diagram free certs F (s.respects free)).F ⋙ systems
    let atLimit := fun v => InferenceTheory.inject D (P.project.obj (src v).val) (claim v)
    let goalsHold := ∀ i, (InferenceTheory.ambient D).Derives (· ∈ (hs i).map atLimit) (atLimit (goals i))
    ((∃ n answer, issue P F sites ne links src claim hs goals n = some answer) ↔ goalsHold) ∧
    (goalsHold ↔ ∃ k word legs, P.Certified sites.toFinset links k word legs ∧
        (s.input k).Witnessed ∧
        Code.execute X a prior (Diagrams.receive (F ⋙ systems) sites src claim hs goals k legs)) := by
  let F := s.diagram free
  refine ⟨compile_iff P F sites ne links src claim hs goals free certs (s.respects free) inside, ?_⟩
  apply Iff.trans (execution_iff X a prior P F sites ne links src claim hs goals
    free certs (s.respects free) inside)
  constructor
  · rintro ⟨k,word,legs,ok,_,run⟩
    exact ⟨k,word,legs,ok,(s.input k).witnessed,run⟩
  · rintro ⟨k,word,legs,ok,_,run⟩
    exact ⟨k,word,legs,ok,(s.input k).stage.issued,run⟩

open Mettapedia.CategoryTheory.IndDiagram (Represents)

/-- Each chosen component of an ind-map is itself checked on open
instances. The receiving presentation can use a different notation,
signature, parser reading and provider vocabulary. -/
theorem transported (inside : P.Inside sites.toFinset links)
    {K : Type} [SmallCategory K] [DecidableEq K]
    {Q : PresentedRoutes.Presentation K} (t : Actions Q) (other : Q.Free) (supported : Q.Supported)
    (targets : List K) (nonempty : targets ≠ []) (edges : List Nat)
    (dest : V → targets.toFinset) (included : Q.Inside targets.toFinset edges)
    (f : (P.diagram free certs (s.diagram free) (s.respects free)).value ⟶
      (Q.diagram other supported (t.diagram other) (t.respects other)).value)
    (send : ∀ v, (s.input (src v).val).Claim → (t.input (dest v).val).Claim)
    (laws : ∀ v, Images (s.input (src v).val) (t.input (dest v).val) (send v))
    (rep : ∀ v, Represents f (P.project.obj (src v).val) (Q.project.obj (dest v).val)
      (arrow (send v) (laws v)))
    (found : ∃ n batch, issue P (s.diagram free) sites ne links src claim hs goals n = some batch) :
    let pushed := fun v => send v (claim v)
    let H := t.diagram other
    (∃ n batch, issue Q H targets nonempty edges dest pushed hs goals n = some batch) ∧
    ∃ k word legs, Q.Certified targets.toFinset edges k word legs ∧
      (t.input k).Witnessed ∧
      Code.execute X a prior (Diagrams.receive (H ⋙ systems) targets dest pushed hs goals k legs) := by
  have issued := carry P (s.diagram free) sites ne links src claim hs goals free certs
    (s.respects free) inside Q (t.diagram other) targets nonempty edges dest other supported
    (t.respects other) included f (fun v => arrow (send v) (laws v)) rep found
  have agreement := t.correspondence X a prior other supported targets nonempty edges dest
    (fun v => send v (claim v)) hs goals included
  exact ⟨issued,agreement.2.mp (agreement.1.mp issued)⟩

end Actions

#print axioms Submission.provenance
#print axioms Submission.revisit
#print axioms Program.read_after
#print axioms Offer.installed
#print axioms Offer.images
#print axioms Actions.all_images
#print axioms Actions.respects
#print axioms Actions.correspondence
#print axioms Actions.transported

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
