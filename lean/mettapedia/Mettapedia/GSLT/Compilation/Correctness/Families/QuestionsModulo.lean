module

public import Mettapedia.GSLT.Compilation.Correctness.Families.EqualSquares
public import Mettapedia.GSLT.Compilation.Correctness.Families.WrittenQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.EqualImages

/-!
# Questions of a file whose squares commute up to an equation

A declared square of interpretations commutes up to an equation if both
routes have the same sorts and judgments, and if the last language proves the
two images of every operator equal, at all arguments. This is asked for every
operator of the first language, also for those that no question mentions. A
language in which both routes are the same map has all these equations. Without
them it could prove more than the last language does.

A question is then read at the stages that it names and carried along all
routes. Its images have to stand in one context and to have equal ends.
Whichever routes are taken, the answer is the same, and the search decides
whether the question holds in the limit of the statements up to equal ends.

Interpretations that commute as texts need none of this. A change of the index
is still compared as text.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.QuestionContexts

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open IndCompiler.Contextual DependentJudgments
open FamilyReading.Receiving (ActionOf)
open SortReadback (bind_ok)

/-- The judgments of a list that contains nothing else. -/
def calls {ds : Signature} {n : Nat} : List (Motion.Goal ds n) → Option (List (Call ds n))
  | [] => some []
  | .judgment c :: rest => (calls rest).map (c :: ·)
  | _ => none

theorem calls_iff {ds : Signature} {n : Nat} {goals : List (Motion.Goal ds n)}
    {cs : List (Call ds n)} : calls goals = some cs ↔ goals = cs.map .judgment := by
  constructor
  · intro read
    induction goals generalizing cs with
    | nil =>
      cases read
      rfl
    | cons g rest ih =>
      cases g with
      | judgment c =>
        obtain ⟨ds,tail,rfl⟩ := Option.map_eq_some_iff.mp read
        rw [ih tail]
        rfl
      | _ => cases read
  · rintro rfl
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [calls,ih]

/-- The question that a list of parts forms, if it forms one. -/
def joined {P : Program} (ps : List (Statement P)) : Option (Motion.Query P.root) :=
  match gathered ps with
  | .error _ => none
  | .ok ⟨s,goals⟩ =>
    match ps,goals with
    | [_,_],[.path l _,.path _ r] => some ⟨_,s.context,[],.path l r⟩
    | _ :: _,.judgment c :: rest => (calls rest).map fun hs => ⟨_,s.context,hs,.judgment c⟩
    | _,_ => none

theorem joined_iff {P : Program} {ps : List (Statement P)} {q : Motion.Query P.root} :
    joined ps = some q ↔ Combined ps q := by
  constructor
  · intro ok
    unfold joined at ok
    split at ok
    · cases ok
    · rename_i s goals formed
      split at ok
      · cases ok
        exact .path formed
      · obtain ⟨hs,read,rfl⟩ := Option.map_eq_some_iff.mp ok
        rw [calls_iff.mp read] at formed
        exact .judgment formed
      · cases ok
  · intro formed
    cases formed with
    | path ok => simp [joined,ok]
    | @judgment x xs s c hs ok =>
      have read : calls (hs.map (Motion.Goal.judgment (ds := P.root.judgments))) = some hs :=
        calls_iff.mpr rfl
      simp [joined,ok,read]

variable {A B : Program} {f : ActionOf A B} {g : ActionOf B A}

/-- If each part has its context taken back, so has the question. -/
theorem gathered_returns {ps : List (Statement A)}
    (back : ∀ x ∈ ps, Returned f g x.claim.val.context)
    {v : Σ s : Frame, List (Motion.Goal A.root.judgments s.size)} (ok : gathered ps = .ok v) :
    Returned f g v.1.context := by
  induction ps generalizing v with
  | nil =>
    cases ok
    rfl
  | cons x xs ih =>
    obtain ⟨tail,read,ok⟩ := bind_ok ok
    obtain ⟨j,met,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    exact (join_image (ih (fun y mem => back y (List.mem_cons_of_mem _ mem)) read)
      (back x List.mem_cons_self) met).1

end Mettapedia.GSLT.FamilyInterpretation.QuestionContexts

namespace Mettapedia.GSLT.FamilyInterpretation.Positive.Family

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open QuestionContexts (Statement Combined joined joined_iff Returned)

variable {J : Type} [SmallCategory J] [DecidableEq J] {P : Presentation J}
  (F : Family (arrowsOnly P)) (free : P.Free) {tip : J}

/-! ### All images of a question at one stage -/

/-- The statements of a list that stand at one stage. -/
def standing (tip : J) (xs : List F.Placed) : List (F.input tip).program.Claim :=
  xs.filterMap fun x => if here : x.1 = tip then some (here ▸ x.2) else none

theorem mem_standing {xs : List F.Placed} {q : (F.input tip).program.Claim}
    (mem : (⟨tip,q⟩ : F.Placed) ∈ xs) : q ∈ F.standing tip xs :=
  List.mem_filterMap.mpr ⟨_,mem,by simp⟩

/-- A question may have been formed in another way. It is the given statement,
or it has to be well formed and alike to it. -/
def likeQuestion (B : Program) (k : Nat) (c : Motion.Query B.root) (q : B.Claim) : Bool :=
  if c = q.val then true
  else if typed : (resolveChecks B.root.entry c.requirements k).isSome then
    B.like k ⟨c,(replay_iff ..).mp ((Option.isSome_iff_exists.mp typed).imp fun _ => resolves _ _)⟩ q
  else false

theorem likeQuestion_sound {B : Program} (formed : B.root.Formed) {k : Nat}
    {c : Motion.Query B.root} {q : B.Claim} (ok : likeQuestion B k c q) :
    ∃ typed, Program.Alike (⟨c,typed⟩ : B.Claim) q := by
  unfold likeQuestion at ok
  split at ok
  · rename_i same
    subst same
    exact ⟨q.property,.same q⟩
  split at ok
  · exact ⟨_,(B.like_iff formed).mp ⟨k,ok⟩⟩
  · cases ok

namespace Entrance

variable {F} (E : F.Entrance) (links laws : List Nat) (k : Nat)

/-- A statement of an original stage and its images in the family. -/
def places (i : Fin E.size) (ask : (E.stage i).Claim) : List F.Placed :=
  F.orbit links k [⟨E.landing i,(E.leg i).claim ask⟩]

/-- The images of one part at a stage, with the names of its objects. -/
def arrivals (tip : J) (x : Σ i, Statement (E.stage i).program) :
    List (Statement (F.input tip).program) :=
  (F.standing tip (E.places links k x.1 x.2.claim)).filterMap fun c =>
    if measured : x.2.tags.length = c.val.depth then some ⟨c,x.2.tags,measured⟩ else none

/-- The declared squares agree on a written question. Whichever routes its
parts take to the common stage, the question that arrives is alike to the
received one. -/
def agrees (tip : J) : E.Written → (F.input tip).program.Claim → Bool
  | .whole i ask,q =>
    let xs := E.places links k i ask
    F.settled links laws k xs && (F.standing tip xs).all fun c => (F.input tip).program.like k c q
  | .parts ps,q =>
    (ps.all fun x => F.settled links laws k (E.places links k x.1 x.2.claim)) &&
    F.settled links laws k (F.orbit links k [⟨tip,q⟩]) &&
    (ps.map (E.arrivals links k tip)).sections.all fun ys =>
      (joined ys).any fun c => likeQuestion (F.input tip).program k c q

variable {E links laws k}

section Agreement

variable (formed : ∀ j, (F.input j).program.root.Formed)
  (all : ∀ n d, P.arrows n = some d → n ∈ links)
  (full : ∀ n e, P.equations n = some e → n ∈ laws)

include free all in
/-- The test sees the image of a part along every route. -/
theorem mem_arrivals {x : Σ i, Statement (E.stage i).program}
    (ok : F.settled links laws k (E.places links k x.1 x.2.claim)) (u : E.landing x.1 ⟶ tip) :
    (x.2.image (E.leg x.1)).image (F.action u) ∈ E.arrivals links k tip x := by
  have here := F.mem_standing (settled_sent free all ok u (F.mem_orbit k (List.mem_singleton_self _)))
  refine List.mem_filterMap.mpr ⟨_,here,?_⟩
  exact dite_eq_left (c := x.2.tags.length = _) x.2.measured

include free all in
theorem received_sections {ps : List (Σ i, Statement (E.stage i).program)}
    (ok : ps.all fun x => F.settled links laws k (E.places links k x.1 x.2.claim))
    (u : ∀ i, E.landing i ⟶ tip) :
    E.received u ps ∈ (ps.map (E.arrivals links k tip)).sections := by
  rw [List.mem_sections]
  induction ps with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (mem_arrivals free all first (u x.1)) (ih rest)

variable {w : E.Written} {q : (F.input tip).program.Claim}
  (ok : E.agrees links laws k tip w q)

include free formed all full ok in
theorem agrees_coherent (route : ∀ i, E.landing i ⟶ tip) : F.Coherent tip q := by
  cases w with
  | whole i ask =>
    obtain ⟨closed,images⟩ := Bool.and_eq_true_iff.mp ok
    have start : (⟨E.landing i,(E.leg i).claim ask⟩ : F.Placed) ∈ E.places links k i ask :=
      F.mem_orbit k (List.mem_singleton_self _)
    have there := List.all_eq_true.mp images _
      (F.mem_standing (settled_sent free all closed (route i) start))
    exact ((settled_coherent free formed all full closed start).later (route i)).alike free
      (((F.input tip).program.like_iff (formed tip)).mp ⟨k,there⟩)
  | parts ps =>
    obtain ⟨closed,_⟩ := Bool.and_eq_true_iff.mp ok
    exact settled_coherent free formed all full (Bool.and_eq_true_iff.mp closed).2
      (F.mem_orbit k (List.mem_singleton_self _))

variable {r : ∀ i : J, i ⟶ tip} (cone : Cone P r) {support : P.Supported}

include formed all full ok cone in
/-- What the written question says in the limit is what the received question
says there. The routes by which its parts arrive make no difference. -/
theorem satisfies_modulo : E.Satisfies (F.ClassHolds free support) w ↔
    F.ClassHolds free support tip q := by
  have like {c : (F.input tip).program.Claim} (h : (F.input tip).program.like k c q) :
      Program.Alike c q := ((F.input tip).program.like_iff (formed tip)).mp ⟨k,h⟩
  cases w with
  | whole i ask =>
    obtain ⟨closed,images⟩ := Bool.and_eq_true_iff.mp ok
    have start : (⟨E.landing i,(E.leg i).claim ask⟩ : F.Placed) ∈ E.places links k i ask :=
      F.mem_orbit k (List.mem_singleton_self _)
    have there := like (List.all_eq_true.mp images _
      (F.mem_standing (settled_sent free all closed (r _) start)))
    have moved := classHolds_later (free := free) (support := support) (r (E.landing i))
      (settled_coherent free formed all full closed start)
    exact moved.symm.trans ⟨fun h => h.alike there,fun h => h.alike there.symm⟩
  | parts ps =>
    obtain ⟨both,forms⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨closed,_⟩ := Bool.and_eq_true_iff.mp both
    have meet (u : ∀ i, E.landing i ⟶ tip) : ∃ c : (F.input tip).program.Claim,
        Combined (E.received u ps) c.val ∧ Program.Alike c q := by
      obtain ⟨c,read,same⟩ := (Option.any_eq_true _ _).mp
        (List.all_eq_true.mp forms _ (received_sections free all closed u))
      obtain ⟨typed,alike⟩ := likeQuestion_sound (formed tip) same
      exact ⟨⟨c,typed⟩,joined_iff.mp read,alike⟩
    constructor
    · rintro ⟨l,u,later⟩
      obtain ⟨c,here,holds⟩ := later tip (r l)
      obtain ⟨d,there,alike⟩ := meet fun i => u i ≫ r l
      obtain rfl : c = d := Subtype.ext (here.unique there)
      exact holds.alike alike
    · intro holds
      obtain ⟨c,here,alike⟩ := meet fun i => r (E.landing i)
      have known := holds.alike alike.symm
      refine ⟨tip,fun i => r (E.landing i),fun l v => ⟨(F.action v).claim c,?_,
        (classHolds_later v known.1).mpr known⟩⟩
      rw [← received_later]
      refine here.image_of_keepsApart fun s read => .of_returned (g := F.action (r l))
        (QuestionContexts.gathered_returns (fun y mem => ?_) read)
      obtain ⟨x,inside,rfl⟩ := List.mem_map.mp mem
      have settled := List.all_eq_true.mp closed x inside
      have back := same_route F free (u := (r (E.landing x.1) ≫ v) ≫ r l) (v := r (E.landing x.1))
        (cone _ _ _) (settled_coherent free formed all full settled
          (F.mem_orbit k (List.mem_singleton_self _)))
      rw [F.compose,F.compose] at back
      exact eq_of_heq back.same_context.2

end Agreement

end Entrance

#print axioms Entrance.satisfies_modulo

end Mettapedia.GSLT.FamilyInterpretation.Positive.Family

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (Plan PositiveImages)
open Reindexing (stay)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc}

namespace TypedDiagram

variable {n : Nat} {plan : Plan n} (D : TypedDiagram r lookup plan)

/-! ### The squares of a file -/

/-- Compare the two routes of a declared square, for every operator. -/
def parallelModulo (args : OpenAction.Arguments) (k : Nat) (e : PresentedRoutes.Equation (Fin (n+1))) : Bool :=
  let i := plan.square.shape.graph.point e.source
  let j := plan.square.shape.graph.point e.target
  compareWords plan.square.shape.index i j e.left e.right fun u v =>
    OpenAction.agreeModulo (D.stage j) k (D.stage i).root.entry (D.along u) (D.along v) args

def commutesModulo (k : Nat) (args : OpenAction.Arguments := .all) : Bool :=
  plan.square.shape.equations.all (D.parallelModulo args k)

/-- Squares that commute as texts need no equation. -/
theorem modulo_of_commutes (ok : D.commutes) (k : Nat) (args : OpenAction.Arguments := .all) :
    D.commutesModulo k args := by
  refine List.all_eq_true.mpr fun e mem => ?_
  obtain ⟨u,v,left,right,same⟩ := compared (List.all_eq_true.mp ok e mem)
  unfold parallelModulo compareWords
  simp only [route_iff.mpr left,route_iff.mpr right]
  exact OpenAction.modulo_of_agree same

/-- The equations between the two images of an operator, for each declared
square that ends at the stage. -/
def Required (args : OpenAction.Arguments) (j : plan.square.shape.graph.Index) (q : (D.stage j).Claim) : Prop :=
  ∃ (i : plan.square.shape.graph.Index) (u v : i ⟶ j), plan.square.shape.index.relation u v ∧
    OpenAction.Required (D.stage j) (D.stage i).root.entry (D.along u) (D.along v) q args

/-- No stage proves more if it is given these equations. -/
theorem adds_nothing {k : Nat} {args : OpenAction.Arguments} (ok : D.commutesModulo k args)
    (j : plan.square.shape.graph.Index)
    (q : (D.stage j).Claim) :
    ((D.stage j).system.adjoin (D.Required args j)).Holds q ↔ (D.stage j).closed q := by
  refine OpenAction.adjoin_closed ?_ q
  rintro q ⟨i,u,v,⟨m,l,w,listed,left,right⟩,needed⟩
  obtain ⟨e,declared,eq⟩ := Option.map_eq_some_iff.mp listed
  cases e
  cases eq
  obtain ⟨a,b,first,second,same⟩ := compared (List.all_eq_true.mp ok _
    (List.mem_of_getElem? (show plan.square.shape.equations[m]? = some _ from declared)))
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (left.symm.trans first))).2
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (right.symm.trans second))).2
  exact OpenAction.required_closed (D.source.readings.input _).stage.formed same needed

/-! ### The family before its squares are compared -/

variable (images : D.PathsAllowed)

/-- The interpretations of a listed diagram. Its squares are left open. -/
def freeFamily : Positive.Family (Positive.arrowsOnly plan.square.shape.index) where
  input i := D.source.readings.input i.name
  action := D.path
  unit i q := Subtype.ext (D.unit i q.val)
  compose := D.path_comp
  agree := by
    rintro _ _ _ _ ⟨_,_,_,none,_⟩
    cases none
  localImages u listed := D.at_listed (fun {_ B} a => PositiveImages a (.any B)) images u listed

/-- The stages of the diagram itself. -/
def freeOwn : (D.freeFamily images).Entrance where
  size := n+1
  name i := plan.square.vertices.entries[i]
  stage := D.source.readings.input
  landing := plan.square.shape.graph.point
  leg i := (stay (D.source.readings.input i)).action

variable {D} in
/-- The stages of another diagram, with its legs into this one. -/
def Legs.freeEntrance {m : Nat} {first : Plan m} {S : TypedDiagram r lookup first}
    (ls : S.Legs D) : (D.freeFamily images).Entrance where
  size := m+1
  name i := first.square.vertices.entries[i]
  stage := S.source.readings.input
  landing i := plan.square.shape.graph.point (ls.dest i)
  leg i := (ls.leg i).action

end TypedDiagram

/-! ### Questions of a file -/

namespace Problem

variable {q : Inquiry} (p : Problem r lookup q)

/-- The stages that a question of the file may name. If the index is
changed, they are the stages of the diagram that is moved. -/
def freeEntrance (images : p.diagram.PathsAllowed) : (p.diagram.freeFamily images).Entrance :=
  match p.change with
  | .ok (some c) => c.legs.freeEntrance images
  | _ => p.diagram.freeOwn images

/-- The numbers of all declared squares. -/
def squares : List Nat := List.range p.plan.square.shape.equations.length

/-- The questions of a file at its common stage. Its squares may commute up to
an equation. Each question is read at the stages that it names, and all its
images at the common stage have to be alike to the one that is received.
The default takes all typed arguments. Choose `.declared` for operations
whose fields carry the abstraction groups of the source grammar. -/
def readModulo (k : Nat) (args : OpenAction.Arguments := .all) : Decode p.Batch := do
  if yes : p.verified k then
    unless p.diagram.commutesModulo k args do
      throw "the interpretations differ on a declared square"
    let qs ← p.diagram.batch q.question
    let E := p.freeEntrance (p.images yes)
    let ws ← E.batch q.question
    unless ws.length = qs.length ∧ (ws.zip qs).all fun x =>
        E.agrees p.plan.square.shape.edges p.squares k p.site.val x.1 x.2.val do
      throw "a question has images that are not known to be equal"
    return qs
  else throw "an interpretation is not verified"

theorem readModulo_sound {k : Nat} {qs : p.Batch} {args : OpenAction.Arguments}
    (ok : p.readModulo k args = .ok qs) :
    ∃ (yes : p.verified k) (ws : List (p.freeEntrance (p.images yes)).Written),
      p.diagram.commutesModulo k args ∧ p.diagram.batch q.question = .ok qs ∧
      (p.freeEntrance (p.images yes)).batch q.question = .ok ws ∧
      List.Forall₂ (fun w (a : TypedDiagram.Request p.diagram.receiver) =>
        (p.freeEntrance (p.images yes)).agrees p.plan.square.shape.edges p.squares k
          p.site.val w a.val) ws qs := by
  unfold readModulo at ok
  split at ok
  · rename_i yes
    dsimp only at ok
    split at ok
    · rename_i squares
      obtain ⟨as,read,rest⟩ := bind_ok ok
      obtain ⟨ws,written,last⟩ := bind_ok rest
      split at last
      · rename_i agreed
        cases Except.ok.inj last
        exact ⟨yes,ws,squares,read,written,List.forall₂_iff_zip.mpr ⟨agreed.1,fun mem =>
          List.all_eq_true.mp agreed.2 _ mem⟩⟩
      · cases last
    · cases ok
  · cases ok

/-- The search decides whether the questions of the file, as they are
written, hold in the limit of the statements up to equal ends. Each answer
comes from one run at one stage. No stage proves more if it is given the
equations that the declared squares need. -/
theorem compile_modulo {k : Nat} {qs : p.Batch} {args : OpenAction.Arguments}
    (ok : p.readModulo k args = .ok qs)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) :
    let d := p.plan.square
    let P := d.shape.index
    let free := d.shape.graph.free
    let support := d.supported p.diagram.source.cone
    let origin := fun _ : Fin qs.length => p.site
    let claim := fun i : Fin qs.length => (qs.get i).val
    ∃ yes : p.verified k,
      let F := p.diagram.freeFamily (p.images yes)
      let E := p.freeEntrance (p.images yes)
      ∃ ws, E.batch q.question = .ok ws ∧
        let holds := ∀ w ∈ ws, E.Satisfies (F.ClassHolds free support) w
        (∀ j q, ((p.diagram.stage j).system.adjoin (p.diagram.Required args j)).Holds q ↔
          (p.diagram.stage j).closed q) ∧
        ((∃ rank, F.searchClasses free d.shape.objects d.shape.nonempty d.shape.edges
          origin claim rank) ↔ holds) ∧
        (holds ↔ ∃ z word legs, P.Certified d.shape.objects.toFinset d.shape.edges z word legs ∧
          load r lookup d.vertices.entries[z.name].site = .ok (F.input z).stage ∧
          (F.input z).Witnessed ∧ (p.diagram.stage z).executePlans X a prior
            (fun i => (p.diagram.path (legs _ p.site.property)).claim (claim i))) := by
  intro d P free support origin claim
  obtain ⟨yes,ws,squares,_,written,agreed⟩ := p.readModulo_sound ok
  refine ⟨yes,?_⟩
  intro F E
  obtain ⟨way,_,cone⟩ := d.legs p.diagram.source.cone
  have formed (j) : (F.input j).program.root.Formed := (F.input j).stage.formed
  have all (m a) (listed : P.arrows m = some a) : m ∈ d.shape.edges := by
    obtain ⟨e,declared⟩ := d.shape.graph.generator_exists listed
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp
      (show d.shape.arrows[m]? = some e from declared)).choose
  have full (m e) (listed : P.equations m = some e) : m ∈ p.squares := by
    obtain ⟨e,declared,_⟩ := Option.map_eq_some_iff.mp listed
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp
      (show d.shape.equations[m]? = some e from declared)).choose
  have each := List.forall₂_iff_get.mp agreed
  have coherent (i : Fin qs.length) : F.Coherent (origin i).val (claim i) :=
    Positive.Family.Entrance.agrees_coherent free formed all full
      (each.2 i.val (i.isLt.trans_eq each.1.symm) i.isLt) fun i => way _
  have same : (∀ i, F.ClassHolds free support (origin i).val (claim i)) ↔
      ∀ w ∈ ws, E.Satisfies (F.ClassHolds free support) w := by
    have one (i : Nat) (h : i < ws.length) (h' : i < qs.length) :=
      Positive.Family.Entrance.satisfies_modulo (support := support) free formed all full
        (each.2 i h h') cone
    constructor
    · intro holds w mem
      obtain ⟨i,h,rfl⟩ := List.getElem_of_mem mem
      exact (one i h (h.trans_eq each.1)).mpr (holds ⟨i,h.trans_eq each.1⟩)
    · intro holds i
      exact (one i.val (i.isLt.trans_eq each.1.symm) i.isLt).mp (holds _ (List.get_mem ws _))
  refine ⟨ws,written,p.diagram.adds_nothing squares,(F.compile_classes free d.shape.objects
    d.shape.nonempty d.shape.edges origin claim support d.shape.inside coherent).trans same,
    same.symm.trans ((F.execute_classes free d.shape.objects d.shape.nonempty d.shape.edges origin
      claim support X a prior d.shape.inside coherent fun i => (qs.get i).property).trans ?_)⟩
  exact exists_congr fun z => exists_congr fun word => exists_congr fun legs =>
    and_congr_right fun _ => (and_iff_right (p.diagram.source.readings.installed z.name)).symm

#print axioms compile_modulo

end Problem
end Mettapedia.GSLT.FamilyInterpretation
