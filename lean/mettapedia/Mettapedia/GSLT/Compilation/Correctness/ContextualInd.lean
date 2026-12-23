module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualSources

/-!
# Filtered compilation of checked contextual modules

The source semantics closes typed sequents under the original movement
clauses, contextual permissions and declared providers. One common
receiving stage serves every question in a batch and every assumption
in each question. At that stage we obtain a checked parse of the files,
a finite formation witness and an execution of the actual Transform queue.

The local theorem has no filteredness assumption. The passage to the
limit requires a filtered category presented by the indicated generators
and equations, and interpretations respecting those equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open DependentJudgments
open Motion.Consequences (Stage)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

namespace Contextual

namespace Program

variable (P : Program)

/-- A source consequence holds in every family of sequents closed under
the declared bodies and permitted children. The parent and child of a
permission are both checked in their own telescope. -/
def consequence (Γ : P.Claim → Prop) (q : Motion.Query P.root) : Prop :=
  ∀ D : Motion.Query P.root → Prop,
    (∀ x : P.Claim, Γ x → D x.val) →
    (∀ y, Motion.Typed P.root y → Motion.Advance P.root D y → D y) →
    (∀ x use, P.grants x use → (∀ y ∈ P.premises use, D y.val) → D x.val) →
    D q

theorem derives_iff (Γ : P.Claim → Prop) (x : P.Claim) :
    P.system.Derives Γ x ↔ P.consequence Γ x.val := by
  constructor
  · intro proof D premise close permit
    refine InferenceTheory.Derives.rec (S := P.system) (Γ := Γ)
      (motive := fun y _ => D y.val) (fun {a} h => premise a h) ?_ proof
    intro y ps used _ ih
    rcases used with ordinary | ⟨use,call,rfl⟩
    · apply close y.val y.property
      apply (Motion.Consequences.used_iff P.root D y.val).mpr
      refine ⟨ps.map Subtype.val,ordinary,?_⟩
      intro q mem
      obtain ⟨p,inside,rfl⟩ := List.mem_map.mp mem
      exact ih p inside
    · exact permit y use call ih
  · intro proof
    let D : Motion.Query P.root → Prop := fun y => ∃ h, P.system.Derives Γ ⟨y,h⟩
    suffices D x.val from this.choose_spec
    refine proof D (fun p h => ⟨p.property,.hyp h⟩) ?_ ?_
    · intro r typed h
      obtain ⟨qs,used,available⟩ := (Motion.Consequences.used_iff P.root D r).mp h
      obtain ⟨ps,rfl,children⟩ := Motion.Consequences.present P.root (P.system.Derives Γ) qs available
      exact ⟨typed,.infer (ps := ps) (.inl used) children⟩
    · intro y use used children
      refine ⟨y.property,.infer (ps := P.premises use) (.inr ⟨use,used,rfl⟩) ?_⟩
      intro z mem
      obtain ⟨_,p⟩ := children z mem
      exact p

theorem run_iff (hs : List P.Claim) (x : P.Claim) :
    RuleExecution.proves P.system X a prior hs x ↔ P.consequence (· ∈ hs) x.val :=
  (RuleExecution.proves_iff _ _ _ _ _ _).trans (P.derives_iff _ _)

open Mettapedia.Computability

/-- An ordinary movement certificate names the same rules in the
contextual code. Additional permissions cannot mask a bad line. -/
def embed (line : P.Claim × Option (Movement.Label P.root)) : P.Claim × Option P.Label :=
  (line.1,line.2.map Sum.inl)

theorem ordinary_packet (hs : List P.Claim) (x : P.Claim)
    (lines : List (P.Claim × Option (Movement.Label P.root))) :
    RuleExecution.accepts P.system P.read hs x (lines.map P.embed) =
      RuleExecution.accepts (Motion.Consequences.system P.root) (Movement.read P.root) hs x lines := by
  let base := RuleExecution.localRules (Motion.Consequences.system P.root) (Movement.read P.root) hs
  let whole := RuleExecution.localRules P.system P.read hs
  have one : (fun seen l => acceptLine whole seen (P.embed l)) = acceptLine base := by
    funext seen l
    obtain ⟨_,_ | _⟩ := l <;> rfl
  have every : established whole (lines.map P.embed) = established base lines := by
    simp only [established,List.foldl_map,one]
  have proj : (lines.map P.embed).map Prod.fst = lines.map Prod.fst := by
    rw [List.map_map]; rfl
  unfold RuleExecution.accepts
  rw [every,proj]

theorem no_permissions (plain : positions P.source = []) (empty : P.services = [])
    (k : Key) (x y : P.Claim) : P.child k x.val ≠ some y.val := by
  cases k with
  | inl i =>
    intro used
    obtain ⟨_,_,_,_,mem,_⟩ := P.at_position used
    simp [plain] at mem
  | inr i => simp [child,empty]

/-- Overlap with ordinary movement can include redundant permissions.
The exact criterion for agreement in all open contexts is derivability
of each licensed parent from its child and any endpoint equations. -/
theorem conservative_iff (mode : Paths) :
    (∀ hs : List P.Claim, ∀ x : P.Claim,
      RuleExecution.proves (P.withPaths mode) X a prior hs x ↔
      RuleExecution.proves (Motion.Consequences.system P.root) X a prior hs x) ↔
    ∀ x use, P.allows mode x use →
      (Motion.Consequences.system P.root).Derives (· ∈ P.premises use) x := by
  have up : ∀ hs : List P.Claim, ∀ x : P.Claim,
      RuleExecution.proves (Motion.Consequences.system P.root) X a prior hs x →
      RuleExecution.proves (P.withPaths mode) X a prior hs x := by
    have lift : ∃ f : Motion.Consequences.system P.root ⟶ (P.withPaths mode), f.map = id := by
      exact ⟨InferenceTheory.Translation.ofRules id (fun {x ps} r =>
        .infer (ps := ps) (.inl r) (fun _ m => .hyp (List.mem_map_of_mem m))),rfl⟩
    intro hs x h
    simpa using (RuleExecution.carries (Motion.Consequences.system P.root) X a prior (P.withPaths mode) id).mp lift hs x h
  constructor
  · intro all x use used
    rw [← RuleExecution.proves_iff (Motion.Consequences.system P.root) X a prior,← all,
      RuleExecution.proves_iff]
    exact .infer (ps := P.premises use) (.inr ⟨use,used,rfl⟩) fun _ h => .hyp h
  · intro redundant hs x
    have down := (P.extends_iff mode (Motion.Consequences.system P.root) id).mpr
      ⟨⟨𝟙 _,rfl⟩,by simpa using redundant⟩
    exact ⟨fun h => by
      simpa using (RuleExecution.carries (P.withPaths mode) X a prior (Motion.Consequences.system P.root) id).mp down hs x h,
      up hs x⟩

end Program

theorem all_roots (s : MovementTelescopes.Selection) (plain : positions s = []) :
    contractions s = s := by
  have eq : (contractions s).sites = s.sites := by
    apply List.filter_eq_self.mpr
    intro site mem
    rcases split_source s site mem with ⟨_,ok⟩ | ⟨_,bad,_⟩
    · simp [ok]
    · simp [plain] at bad
  obtain ⟨⟨parts,rs⟩,target,distinct⟩ := s
  simpa only [contractions,MovementTelescopes.Selection.mk.injEq,
    MovementTelescopes.Declarations.mk.injEq, true_and, and_true] using eq

/-- The two declaration readers agree on their common fragment.
Here the movement reader keeps every declaration at the root and
the provider vocabulary is checked independently. -/
theorem Selection.ordinary_iff (s : Selection) (docs : ModuleGrammar.Files Atom) (P : Program)
    (plain : positions P.source = []) (base : s.OrdinaryReading) :
    s.read docs = .ok P ↔
      Motion.read docs.library docs.main s.name s.advice = .ok P.root ∧
        s.services P.root = .ok P.services := by
  have observed : Motion.load s.name s.advice docs = some P.root ↔
      Motion.read docs.library docs.main s.name s.advice = .ok P.root := by
    unfold Motion.load
    cases Motion.read docs.library docs.main s.name s.advice <;> simp [Except.toOption]
  rw [Selection.read_iff,Selection.Provides,s.ordinary_sites docs base,← observed,Motion.load_iff,
    Motion.Provides,P.selected,all_roots _ plain,and_assoc]

namespace Installation

variable (A : Installation)

/-- If no original position is a pure context declaration, the
ordinary movement reader takes precisely the same selected source. -/
def ordinary (plain : positions A.program.source = []) (base : A.source.pick.OrdinaryReading) : Stage where
  parser := A.source.parser
  input := A.source.input
  selection := A.source.pick.name
  theory := A.program.root
  formed := A.formed
  original := by
    obtain ⟨docs,parsed,selected,_,_⟩ := A.original
    refine ⟨docs,parsed,?_,Motion.Advice.exactly _⟩
    rw [A.source.pick.ordinary_sites docs base] at selected
    rw [A.program.selected,all_roots _ plain]
    exact selected

/-- The ordinary reader uses literal paths. On the common path
convention its full derivability agrees with the contextual reader. -/
theorem ordinary_iff (plain : positions A.program.source = [])
    (base : A.source.pick.OrdinaryReading) (empty : A.program.services = []) (x : A.program.Claim) :
    RuleExecution.proves (A.program.withPaths .literal) X a prior [] x ↔
      (A.ordinary plain base).FromFiles x := by
  have eq := (A.program.conservative_iff X a prior .literal).mpr
    (by
      rintro x (⟨k,c,_,y,_⟩ | ((law | ⟨i,j,ps⟩) | ⟨n,source⟩)) ok
      · exact (A.program.no_permissions plain empty k c y (A.program.central ok)).elim
      · cases ((A.program.conversion_iff .literal x law).mp ok).1
      · simp [Program.allows,empty] at ok
      · cases n <;> simp [Program.allows] at ok)
  exact (eq [] x).trans ((RuleExecution.closed (Motion.Consequences.system A.program.root) X a prior x).trans
    ((A.ordinary plain base).from_files_iff x).symm)

/-- Ordinary declarations also run unchanged with native path semantics,
even if the receiver has additional providers. -/
theorem to_native (plain : positions A.program.source = []) (base : A.source.pick.OrdinaryReading)
    (x : A.program.Claim)
    (source : (A.ordinary plain base).FromFiles x) :
    RuleExecution.proves A.program.system X a prior [] x := by
  have proof := ((A.ordinary plain base).from_files_iff x).mp source
  have emb : ∃ f : Motion.Consequences.system A.program.root ⟶ A.program.system, f.map = id := by
    exact ⟨InferenceTheory.Translation.ofRules id (fun {x ps} r =>
      .infer (ps := ps) (.inl r) (fun _ m => .hyp (List.mem_map_of_mem m))),rfl⟩
  have old := (RuleExecution.closed (Motion.Consequences.system A.program.root) X a prior x).mpr proof
  exact (RuleExecution.carries (Motion.Consequences.system A.program.root)
    X a prior A.program.system id).mp emb [] x old

end Installation

abbrev theory (A : Installation) := A.program.system
abbrev Language := InducedCategory InferenceTheory theory
abbrev systems : Language ⥤ InferenceTheory := inducedFunctor theory

namespace Language

abbrev installation (A : Language) : Installation := A
abbrev program (A : Language) := A.installation.program
abbrev Claim (A : Language) := A.program.Claim

/-- A successful target answer for each open instance realizes a map.
Positions and step providers are tested on precisely the same footing
as the original clauses. The source instance quantifier can be infinite. -/
theorem interpretation (A B : Language) (f : A.Claim → B.Claim) :
    (∃ h : A ⟶ B, (systems.map h).map = f) ↔
      ∀ x l ps, A.program.read x l = some ps →
        ∃ n w, B.program.code.issue (ps.map f,f x) n = some w := by
  refine Iff.trans ?_ (Code.maps A.program.code B.program.code f)
  exact ⟨fun ⟨h,eq⟩ => ⟨systems.map h,eq⟩,
    fun ⟨h,eq⟩ => ⟨InducedCategory.homMk h,eq⟩⟩

end Language

#print axioms Program.derives_iff
#print axioms Program.run_iff
#print axioms Program.ordinary_packet
#print axioms Program.conservative_iff
#print axioms Selection.ordinary_iff
#print axioms Installation.ordinary_iff
#print axioms Installation.to_native
#print axioms Language.interpretation

end Contextual
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open Mettapedia.GSLT.Scope.DisparitySearch (diagonal exists_diagonal_eq)

namespace Code

variable {S : InferenceTheory.{0}} (C : Code S) {m : Nat}

def batches (m : Nat) : Enumeration (Fin m → C.Lines) :=
  Enumeration.finite (B := fun _ : Fin m => C.Lines) (fun _ => C.proposals)

variable [DecidableEq S.Judgment] (qs : Fin m → Request S)

/-- Keep the actual lines accepted at one search rank. -/
def packet (n : Nat) : Option (Fin m → C.Lines) :=
  ((C.batches m).atRank n).filter fun w =>
    (List.finRange m).all fun i => RuleExecution.accepts S C.read (qs i).1 (qs i).2 (w i)

theorem erased (n : Nat) : (C.packet qs n).isSome = C.tryAll qs n := by
  have eq {W : Type} (x : Option W) (p : W → Bool) : (x.filter p).isSome = x.any p := by
    cases x with
    | none => rfl
    | some y => cases h : p y <;> simp [Option.filter,h]
  exact eq _ _

theorem packet_iff (w : Fin m → C.Lines) :
    (∃ n, C.packet qs n = some w) ↔
      ∀ i, RuleExecution.accepts S C.read (qs i).1 (qs i).2 (w i) := by
  obtain ⟨n,here⟩ := (C.batches m).reaches w
  simp only [packet,Option.filter_eq_some_iff,List.all_eq_true,List.mem_finRange,forall_const]
  exact ⟨fun ⟨_,_,accepted⟩ => accepted,fun accepted => ⟨n,here,accepted⟩⟩

end Code

namespace Diagrams

variable {J : Type} [SmallCategory J] [DecidableEq J] {m : Nat}
  (P : PresentedRoutes.Presentation J)
  (D : J ⥤ InferenceTheory.{0}) (codes : ∀ j, Code (D.obj j))
  [deq : ∀ j, DecidableEq (D.obj j).Judgment]
  (sites : List J) (ne : sites ≠ []) (links : List Nat)
  {V : Type} (src : V → sites.toFinset)
  (claim : ∀ v, (D.obj (src v).val).Judgment)
  (hs : Fin m → List V) (goals : Fin m → V)

/-- The receiver determines the types of its certificates. The caller
keeps the successful rank so it can also replay the chosen routes. -/
def issue (n : Nat) :
    Option (Σ k : J, (∀ i ∈ sites.toFinset, i ⟶ k) × (Fin m → (codes k).Lines)) :=
  let (r,d) := diagonal n
  (P.visit sites ne links r).bind fun ⟨k,legs⟩ =>
    let qs := receive D sites src claim hs goals k legs
    ((codes k).packet qs d).map fun w => ⟨k,legs,w⟩

theorem erasure (n : Nat) :
    (issue P D codes sites ne links src claim hs goals n).isSome =
      search P D codes sites ne links src claim hs goals n := by
  unfold issue search PresentedRoutes.Presentation.search
  cases found : P.visit sites ne links (diagonal n).1 with
  | none => simp [found]
  | some c =>
    obtain ⟨k,legs⟩ := c
    simp [found,Code.erased]

theorem issued_iff (k : J) (legs : ∀ i ∈ sites.toFinset, i ⟶ k)
    (w : Fin m → (codes k).Lines) :
    (∃ n, issue P D codes sites ne links src claim hs goals n = some ⟨k,legs,w⟩) ↔
      P.Inside sites.toFinset links ∧ (∃ word, P.Certified sites.toFinset links k word legs) ∧
        ∀ i, let q := receive D sites src claim hs goals k legs i
             RuleExecution.accepts (D.obj k) (codes k).read q.1 q.2 (w i) := by
  constructor
  · rintro ⟨n,found⟩
    unfold issue at found
    obtain ⟨⟨j,u⟩,visited,receipt⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨data,ok,same⟩ := Option.map_eq_some_iff.mp receipt
    cases same
    obtain ⟨inside,issued⟩ := P.visit_sound visited
    exact ⟨inside,⟨_,issued⟩,((codes k).packet_iff (receive D sites src claim hs goals k legs) _).mp ⟨_,ok⟩⟩
  · rintro ⟨inside,⟨word,issued⟩,ok⟩
    obtain ⟨a,ha⟩ := P.visit_complete ne inside issued
    obtain ⟨b,hb⟩ := ((codes k).packet_iff (receive D sites src claim hs goals k legs) w).mpr ok
    obtain ⟨n,both⟩ := exists_diagonal_eq a b
    exact ⟨n,by simp [issue,both,ha,hb]⟩

/-- At a specified receiver, listing all possible local certificates
is equivalent to a run of the single installed Transform call queue.
No stage elsewhere in the diagram has to meet a coverage obligation. -/
theorem at_receiver (k : J) (legs : ∀ i ∈ sites.toFinset, i ⟶ k) :
    (∃ n w, issue P D codes sites ne links src claim hs goals n = some ⟨k,legs,w⟩) ↔
      P.Inside sites.toFinset links ∧ (∃ word, P.Certified sites.toFinset links k word legs) ∧
        Code.execute X a prior (receive D sites src claim hs goals k legs) := by
  rw [← (codes k).tryAll_iff X a prior,exists_comm]
  simp only [issued_iff,exists_and_left,← Code.erased,Option.isSome_iff_exists]
  rw [exists_comm (α := Nat)]
  simp only [Code.packet_iff]

end Diagrams

namespace Contextual

variable {J : Type} [SmallCategory J] [DecidableEq J] {m : Nat}
  (P : PresentedRoutes.Presentation J) (F : J ⥤ Language)
  (sites : List J) (ne : sites ≠ []) (links : List Nat)
  {V : Type} (src : V → sites.toFinset)
  (claim : ∀ v, (F.obj (src v).val).Claim)
  (hs : Fin m → List V) (goals : Fin m → V)

local instance claimEquality (j : J) : DecidableEq ((F ⋙ systems).obj j).Judgment :=
  inferInstanceAs (DecidableEq (F.obj j).Claim)

abbrev code (k : J) : Code ((F ⋙ systems).obj k) := (F.obj k).program.code

def issue (n : Nat) :=
  Diagrams.issue P (F ⋙ systems) (code F) sites ne links src claim hs goals n

/-- A batch obtained by running the compiler comes from one certified
receiver, one replayable source installation and one execution. Conversely
every certified receiver supporting the batch is eventually visited. -/
theorem at_receiver (k : J) (legs : ∀ i ∈ sites.toFinset, i ⟶ k) :
    (∃ n w, issue P F sites ne links src claim hs goals n = some ⟨k,legs,w⟩) ↔
      P.Inside sites.toFinset links ∧
      (∃ word, P.Certified sites.toFinset links k word legs) ∧
      (∃ h p, Installation.check (F.obj k).installation.source p h = some (F.obj k).installation) ∧
      Code.execute X a prior (Diagrams.receive (F ⋙ systems) sites src claim hs goals k legs) := by
  unfold issue
  rw [Diagrams.at_receiver X a prior]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    (and_iff_right (F.obj k).installation.issued).symm

/-- The diagram carries checked contextual programs. All codes are
constructed from those programs, including the rule and provider
positions. Existence of an emitted batch is equivalent to derivability
of the whole open family at the filtered limit. -/
theorem compile_iff (free : P.Free) (certs : P.Supported) (respects : P.Respects F)
    (inside : P.Inside sites.toFinset links) :
    let D := (P.diagram free certs F respects).F ⋙ systems
    let atLimit := fun v => InferenceTheory.inject D (P.project.obj (src v).val) (claim v)
    (∃ n batch, issue P F sites ne links src claim hs goals n = some batch) ↔
      ∀ i, (InferenceTheory.ambient D).Derives (· ∈ (hs i).map atLimit) (atLimit (goals i)) := by
  let D := (P.diagram free certs F respects).F ⋙ systems
  have joint := FilteredSequents.simultaneous P free certs D inside src claim hs goals
  simp only [issue,← Option.isSome_iff_exists,Diagrams.erasure,Diagrams.search,
    P.search_iff,and_iff_right inside,Code.all_iff]
  exact joint.symm

include ne in
/-- Direct correspondence with Transform: one installation of the
actual source files and one queue run suffice for all the hypotheses
and conclusions. No equality or transport of histories is required. -/
theorem execution_iff (free : P.Free) (certs : P.Supported) (respects : P.Respects F)
    (inside : P.Inside sites.toFinset links) :
    let D := (P.diagram free certs F respects).F ⋙ systems
    let atLimit := fun v => InferenceTheory.inject D (P.project.obj (src v).val) (claim v)
    (∀ i, (InferenceTheory.ambient D).Derives (· ∈ (hs i).map atLimit) (atLimit (goals i))) ↔
      ∃ k word legs, P.Certified sites.toFinset links k word legs ∧
        (∃ h p, Installation.check (F.obj k).installation.source p h = some (F.obj k).installation) ∧
        Code.execute X a prior (Diagrams.receive (F ⋙ systems) sites src claim hs goals k legs) := by
  refine Iff.trans
    (compile_iff P F sites ne links src claim hs goals free certs respects inside).symm ?_
  constructor
  · rintro ⟨n,⟨k,legs,w⟩,issued⟩
    obtain ⟨_,⟨word,valid⟩,run⟩ :=
      (at_receiver X a prior P F sites ne links src claim hs goals k legs).mp ⟨n,w,issued⟩
    exact ⟨k,word,legs,valid,run⟩
  · rintro ⟨k,word,legs,valid,run⟩
    obtain ⟨n,w,issued⟩ := (at_receiver X a prior P F sites ne links src claim hs goals k legs).mpr
      ⟨inside,⟨word,valid⟩,run⟩
    exact ⟨n,_,issued⟩

open Mettapedia.CategoryTheory.IndDiagram (mapHom Represents)

/-- The target presentation can change its entire index category. Supply
a representative of the same ind-morphism at each occurrence in the
original question. The receiving search finds a common cone and its own
proofs, with no request to map earlier proof histories. -/
theorem carry (free : P.Free) (certs : P.Supported) (respects : P.Respects F)
    (inside : P.Inside sites.toFinset links)
    {K : Type} [SmallCategory K] [DecidableEq K]
    (Q : PresentedRoutes.Presentation K) (H : K ⥤ Language)
    (targets : List K) (nonempty : targets ≠ []) (edges : List Nat)
    (dest : V → targets.toFinset)
    (other : Q.Free) (supported : Q.Supported) (coherent : Q.Respects H)
    (included : Q.Inside targets.toFinset edges)
    (f : (P.diagram free certs F respects).value ⟶ (Q.diagram other supported H coherent).value)
    (leg : ∀ v, F.obj (src v).val ⟶ H.obj (dest v).val)
    (rep : ∀ v, Represents f (P.project.obj (src v).val) (Q.project.obj (dest v).val) (leg v))
    (answer : ∃ n batch, issue P F sites ne links src claim hs goals n = some batch) :
    ∃ n batch, issue Q H targets nonempty edges dest
      (fun v => (systems.map (leg v)).map (claim v)) hs goals n = some batch := by
  let D := (P.diagram free certs F respects).F ⋙ systems
  let E := (Q.diagram other supported H coherent).F ⋙ systems
  let send := InferenceTheory.transport (mapHom systems f)
  let x := fun v => InferenceTheory.inject D (P.project.obj (src v).val) (claim v)
  let y := fun v => InferenceTheory.inject E (Q.project.obj (dest v).val)
    ((systems.map (leg v)).map (claim v))
  have square (v) : send.map (x v) = y v :=
    InferenceTheory.transport_inject ((rep v).map systems) (claim v)
  apply (compile_iff Q H targets nonempty edges dest _ hs goals other supported coherent included).mpr
  intro i
  have proved := (compile_iff P F sites ne links src claim hs goals free certs respects inside).mp answer i
  have carried : (InferenceTheory.ambient E).Derives (· ∈ (hs i).map y)
      (send.map (x (goals i))) := by
    refine send.derives (Γ := fun j => j ∈ (hs i).map x)
      (Δ := fun j => j ∈ (hs i).map y) ?_ proved
    intro w member
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp member
    exact .hyp (List.mem_map.mpr ⟨v,hv,(square v).symm⟩)
  rw [square] at carried
  exact carried

#print axioms Code.packet_iff
#print axioms Diagrams.erasure
#print axioms Diagrams.issued_iff
#print axioms Diagrams.at_receiver
#print axioms at_receiver
#print axioms compile_iff
#print axioms execution_iff
#print axioms carry

end Contextual
end Mettapedia.GSLT.Compilation.Correctness.IndCompiler
