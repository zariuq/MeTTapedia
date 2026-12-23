module

public import Mettapedia.GSLT.Compilation.Correctness.Families.OpenCompilation
public import Mettapedia.GSLT.Compilation.Correctness.Families.FixedQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionStages
public import Mettapedia.GSLT.Compilation.Correctness.Observations.NamedSorts

/-!
# A question of a file at the stages it names

The search receives a question at the common stage of a listed diagram.
The author wrote its parts in the languages of the stages that they name.
Here a question is read at those stages alone. A route of the diagram is
a composite of its arrows, so the question that the search receives is the
one that the written parts form at the common stage.

What the search decides is therefore a statement about the question as
it is written. This holds for every property that is the same before and
after an interpretation, in particular for truth in the limit of the
positive facts and for derivability from the rules of all stages.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Square

open _root_.CategoryTheory
open Mettapedia.GSLT.Control.ListedStageRoutes (listed readRoute readRoute_append)
open PresentedRoutes

/-- The written routes to the common stage commute with every path of
the diagram, up to the equations of its presentation. -/
theorem legs {n : Nat} (d : Square n) (ok : d.check) :
    ∃ r : ∀ i : d.shape.graph.Index, i ⟶ d.shape.graph.point d.tip,
      (∀ i, d.shape.index.read i (d.words i) = some ⟨_,r i⟩) ∧
      ∀ (i j : d.shape.graph.Index) (u : i ⟶ j),
        d.shape.index.project.map (u ≫ r j) = d.shape.index.project.map (r i) := by
  obtain ⟨legs,reads,squares⟩ := d.certified ok
  let r i := legs i (d.shape.member i)
  have single {i j : d.shape.graph.Index} (u : i ⟶ j) (given : listed d.shape.index.arrows u) :
      d.shape.index.project.map (u ≫ r j) = d.shape.index.project.map (r i) := by
    obtain ⟨k,hk⟩ := given
    obtain ⟨e,he⟩ := d.shape.graph.generator_exists hk
    have mem : k ∈ d.shape.edges :=
      List.mem_range.mpr (List.getElem?_eq_some_iff.mp (show d.shape.arrows[k]? = some e from he)).choose
    have edge : d.shape.index.read i [k] = some ⟨j,u⟩ := by
      simp [Presentation.read,readRoute,hk]
    exact (d.shape.index.found_iff d.shape.graph.free
      (readRoute_append edge (reads j (d.shape.member j))) (reads i (d.shape.member i))).mp
        (squares k mem _ hk)
  refine ⟨r,fun i => reads i _,fun i j u => ?_⟩
  induction d.shape.graph.free.generated u with
  | of u given => exact single u given
  | id => rw [Category.id_comp]
  | comp_of u v _ given ih =>
    rw [Category.assoc,Functor.map_comp,single v given,← Functor.map_comp]
    exact ih

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Square

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.Control.ListedStageRoutes (readRoute)
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (Plan Hop ActionOf OpenInterpretation positive)
open Reindexing (Passage follow precede stay)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

/-! ### Routes with several parts -/

section Follow

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {k : Nat}

/-- One route after another is a route, and its action is the composite. -/
theorem follow_append {w : Vertex} {y : Submission} (last : submit r lookup w.site = .ok y)
    {z : Vertex} {c : Submission} (mid : submit r lookup z.site = .ok c) {more : List Hop}
    {q : Passage c y} (second : follow r lookup k w y last z c mid more = some q) :
    ∀ (hops : List Hop) (v : Vertex) (x : Submission) (start : submit r lookup v.site = .ok x)
      (p : Passage x c), follow r lookup k z c mid v x start hops = some p →
      ∃ s, follow r lookup k w y last v x start (hops ++ more) = some s ∧
        s.action.val = p.action.val.thenMap q.action.val := by
  intro hops
  induction hops with
  | nil =>
    intro v x start p first
    unfold follow at first
    split at first
    · rename_i same
      subst same
      cases Except.ok.inj (start.symm.trans mid)
      cases Option.some.inj first
      exact ⟨q,second,(OpenAction.identity_left _).symm⟩
    · cases first
  | cons h rest ih =>
    intro v x start p first
    unfold follow at first
    simp only [guard] at first
    split at first
    swap
    · cases first
    rename_i origin
    simp only [bind,pure,Option.bind_some] at first
    split at first
    · cases first
    · rename_i b chosen
      obtain ⟨hop,parsed,first⟩ := Option.bind_eq_some_iff.mp first
      split at first
      · cases first
      · rename_i a typed
        obtain ⟨tail,going,eq⟩ := Option.bind_eq_some_iff.mp first
        cases Option.some.inj eq
        obtain ⟨s,found,same⟩ := ih _ _ chosen tail going
        refine ⟨precede a s hop (Receiving.atRank_iff.mp typed).1,?_,?_⟩
        · rw [List.cons_append]
          unfold follow
          simp only [guard]
          split
          swap
          · exact absurd origin (by assumption)
          simp only [bind,pure,Option.bind_some]
          split
          · rename_i bad
            cases chosen.symm.trans bad
          · rename_i b' chosen'
            obtain rfl := Except.ok.inj (chosen.symm.trans chosen')
            refine Option.bind_eq_some_iff.mpr ⟨hop,parsed,?_⟩
            split
            · rename_i bad
              cases typed.symm.trans bad
            · rename_i a' typed'
              cases Option.some.inj (typed.symm.trans typed')
              exact Option.bind_eq_some_iff.mpr ⟨s,found,rfl⟩
        · change a.val.thenMap s.action.val = (a.val.thenMap tail.action.val).thenMap q.action.val
          rw [same,OpenAction.associative]

end Follow

namespace TypedDiagram

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} (D : TypedDiagram r lookup plan)

/-! ### Diagrams whose arrows act on open derivations -/

theorem strict_open (given : D.Strict) {i j : plan.square.shape.graph.Index}
    (u : plan.square.shape.graph.Link i j) : OpenInterpretation (D.atLink u) :=
  (Positive.open_iff_images (s := D.source.readings.input i.name)
    (t := D.source.readings.input j.name) _).mpr (given u).toImages

theorem strict_allowed (given : D.Strict) : D.PathsAllowed :=
  fun u => (D.strict_open given u).images _

theorem open_family (given : D.Strict) (agreement : D.commutes) :
    (D.positiveFamily agreement (D.strict_allowed given)).Open :=
  fun u listed => D.at_listed (fun a => OpenInterpretation a) (D.strict_open given) u listed

/-- Questions with hypotheses from several stages of a listed diagram. No
image of a rule has to be written, it is enough that each map has one. -/
theorem compile_strict (given : D.Strict) (agreement : D.commutes)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)
    {Q : Type} {m : Nat} (src : Q → plan.square.shape.objects.toFinset)
    (claim : ∀ q, (D.stage (src q).val).Claim)
    (hs : Fin m → List Q) (goals : Fin m → Q) :
    let d := plan.square
    let P := d.shape.index
    let s := actions given agreement
    let F := s.diagram d.shape.graph.free
    let L := (P.diagram d.shape.graph.free (d.supported D.source.cone) F
      (s.respects d.shape.graph.free)).F ⋙ systems
    let atLimit := fun v => InferenceTheory.inject L (P.project.obj (src v).val) (claim v)
    let holds := ∀ i, (InferenceTheory.ambient L).Derives (· ∈ (hs i).map atLimit) (atLimit (goals i))
    ((∃ k answer, issue P F d.shape.objects d.shape.nonempty d.shape.edges src claim hs goals k =
        some answer) ↔ holds) ∧
    (holds ↔ ∃ k word legs, P.Certified d.shape.objects.toFinset d.shape.edges k word legs ∧
      load r lookup d.vertices.entries[k.name].site = .ok (s.input k).stage ∧
      (s.input k).Witnessed ∧ Code.execute X a prior
        (Diagrams.receive (F ⋙ systems) d.shape.objects src claim hs goals k legs)) :=
  plan.square.compiler X a prior D.source.cone D.source.readings (generators given)
    (laws given agreement) src claim hs goals

/-! ### Routes are composites of arrows -/

/-- Following the maps along a word of the diagram composes its arrows. -/
theorem follow_word {j : plan.square.shape.graph.Index} (word : List Nat) :
    ∀ (hops : List Hop) (i : plan.square.shape.graph.Index) (u : i ⟶ j),
      plan.square.shape.index.read i word = some ⟨j,u⟩ →
      List.Forall₂ (fun k h => plan.maps[k]? = some h) word hops →
      ∃ via, follow r lookup D.rank plan.square.vertices.entries[j.name]
          (D.source.readings.input j.name) (D.source.readings.selected j.name)
          plan.square.vertices.entries[i.name] (D.source.readings.input i.name)
          (D.source.readings.selected i.name) hops = some via ∧ via.action.val = D.along u := by
  induction word with
  | nil =>
    rintro _ i u read ⟨⟩
    cases Option.some.inj read
    exact ⟨stay _,by simp [follow],rfl⟩
  | cons k word ih =>
    rintro _ i u read (_ | ⟨first,rest⟩)
    rename_i hop hops
    cases declared : plan.square.shape.arrows[k]? with
    | none =>
      have nothing : plan.square.shape.index.arrows k = none := by
        cases seen : plan.square.shape.index.arrows k with
        | none => rfl
        | some d =>
          obtain ⟨e,he⟩ := plan.square.shape.graph.generator_exists seen
          cases he.symm.trans declared
      simp [Presentation.read,readRoute,nothing] at read
    | some e =>
      have listed := plan.square.shape.graph.at_generator (n := k) (e := e) declared
      change plan.square.shape.index.arrows k = _ at listed
      simp only [Presentation.read,readRoute,listed] at read
      split at read <;> try contradiction
      rename_i same
      subst same
      obtain ⟨⟨t,v⟩,later,eq⟩ := Option.map_eq_some_iff.mp read
      cases eq
      let l : plan.square.shape.graph.Link ⟨e.source⟩ ⟨e.target⟩ := ⟨k,e.label,declared⟩
      obtain ⟨more,going,composed⟩ := ih hops _ v later rest
      obtain ⟨h,found,reads,typed⟩ := D.atLink_source l
      obtain ⟨h',found',before,after,label,_⟩ := D.source.maps_parsed l
      cases Option.some.inj (found.symm.trans found')
      cases Option.some.inj (first.symm.trans found)
      obtain ⟨b,c,lab,ss,os,ms,acts⟩ := hop
      dsimp only at before after label
      subst before after label
      refine ⟨precede (D.atLink l) more _ (Receiving.atRank_iff.mp typed).1,?_,?_⟩
      · unfold follow
        simp only [guard]
        split
        swap
        · exact absurd rfl (by assumption)
        simp only [bind,pure,Option.bind_some]
        split
        · rename_i bad
          cases (D.source.readings.selected _).symm.trans bad
        · rename_i mid chosen
          obtain rfl := Except.ok.inj ((D.source.readings.selected _).symm.trans chosen)
          erw [reads]
          simp only [Except.toOption,Option.bind_some]
          split
          · rename_i bad
            cases typed.symm.trans bad
          · rename_i act seen
            cases Option.some.inj (typed.symm.trans seen)
            exact Option.bind_eq_some_iff.mpr ⟨more,going,rfl⟩
      · change (D.atLink l).val.thenMap more.action.val =
          D.along (eqToHom rfl ≫ (Paths.of _).map l ≫ v)
        rw [composed,eqToHom_refl,Category.id_comp,D.join]
        exact congrArg (fun z => z.thenMap (D.along v)) (D.generator l).symm

/-! ### The table of origins -/

section Origins

private theorem site_eq {v w : Site} (same : (v == w) = true) : v = w := by
  rcases v with ⟨a,b,c⟩
  rcases w with ⟨a',b',c'⟩
  have parts : (a == a' && (b == b' && c == c')) = true := same
  simp only [Bool.and_eq_true,beq_iff_eq] at parts
  obtain ⟨rfl,rfl,rfl⟩ := parts
  rfl

private theorem vertex_eq {v w : Vertex} (same : (v == w) = true) : v = w := by
  rcases v with ⟨a,b⟩
  rcases w with ⟨a',b'⟩
  have parts : (a == a' && b == b') = true := same
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp parts
  cases beq_iff_eq.mp one
  cases site_eq two
  rfl

/-- A loop that adds one row for each entry gives one row per entry. -/
private theorem loop_rows {α β γ : Type} {step : α → List β → Decode (ForInStep (List β))}
    {f : α → γ} {g : β → γ}
    (each : ∀ a s v, step a s = .ok v → ∃ b, v = .yield (b :: s) ∧ g b = f a) :
    ∀ (xs : List α) (init out : List β), forIn xs init step = .ok out →
      ∃ rows : List β, out = rows.reverse ++ init ∧ rows.map g = xs.map f := by
  intro xs
  induction xs with
  | nil =>
    intro init out ok
    cases Except.ok.inj ok
    exact ⟨[],rfl,rfl⟩
  | cons a xs ih =>
    intro init out ok
    rw [List.forIn_cons] at ok
    obtain ⟨v,one,ok⟩ := bind_ok ok
    obtain ⟨b,rfl,fits⟩ := each a init v one
    obtain ⟨rows,rfl,all⟩ := ih _ _ ok
    exact ⟨b :: rows,by simp,by rw [List.map_cons,List.map_cons,fits,all]⟩

variable {raw : Atom}

/-- Without a change of index the origins are the stages themselves. -/
theorem own_origins (ok : Receiving.diagram r lookup raw = .ok ⟨n,plan⟩)
    (plain : ∀ a b c, raw ≠ .expression [.symbol "along",a,b,c]) :
    readSquare raw = .ok ⟨n,plan.square⟩ ∧
      plan.origins = (List.finRange (n+1)).map fun i => (plan.square.vertices.entries[i],i,[]) := by
  rcases plan with ⟨sq,origs,ms⟩
  unfold Receiving.diagram at ok
  dsimp only at ok
  split at ok
  · exact absurd rfl (plain _ _ _)
  · obtain ⟨⟨base,prior⟩,hbp,ok⟩ := bind_ok ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj hbp)
    dsimp only at ok
    obtain ⟨⟨n0,d⟩,written,ok⟩ := bind_ok ok
    obtain ⟨installed,_,ok⟩ := bind_ok ok
    obtain ⟨maps,_,ok⟩ := bind_ok ok
    obtain ⟨out,loop,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    obtain ⟨rows,rfl,all⟩ := loop_rows (f := fun i => (d.vertices.entries[i],i,([] : List Hop)))
      (g := id) (fun i s v h => ⟨_,(Except.ok.inj h).symm,rfl⟩) _ _ _ loop
    exact ⟨written,by simpa using all⟩

/-- With a change of index the origins are the stages of the diagram that
is moved, in their written order. -/
theorem moved_origins {src legs target : Atom}
    (ok : Receiving.diagram r lookup (.expression [.symbol "along",src,legs,target]) =
      .ok ⟨n,plan⟩) :
    ∃ m, ∃ d : Square m, readSquare src = .ok ⟨m,d⟩ ∧
      plan.origins.map Prod.fst = d.vertices.entries.toList := by
  rcases plan with ⟨sq,origs,ms⟩
  unfold Receiving.diagram at ok
  dsimp only at ok
  obtain ⟨⟨m,d⟩,written,ok⟩ := bind_ok ok
  obtain ⟨ls,_,ok⟩ := bind_ok ok
  split at ok
  · rename_i size
    obtain ⟨⟨base,prior⟩,hbp,ok⟩ := bind_ok ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj hbp)
    dsimp only at ok
    obtain ⟨⟨n0,d1⟩,_,ok⟩ := bind_ok ok
    obtain ⟨installed,_,ok⟩ := bind_ok ok
    obtain ⟨maps,_,ok⟩ := bind_ok ok
    obtain ⟨out,loop,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    refine ⟨m,d,written,?_⟩
    have each := loop_rows (f := Prod.fst) (g := Prod.fst) ?_ _ _ _ loop
    · obtain ⟨rows,rfl,all⟩ := each
      simp only [List.append_nil,List.reverse_reverse]
      rw [all]
      exact List.map_fst_zip (by simpa using (beq_iff_eq.mp size).ge)
    · intro x s v h
      obtain ⟨_,_,h⟩ := bind_ok h
      obtain ⟨_,_,h⟩ := bind_ok h
      obtain ⟨_,_,h⟩ := bind_ok h
      split at h
      · exact ⟨_,(Except.ok.inj h).symm,rfl⟩
      · cases h
  · cases ok

/-- The first row of a stage stands where the stage is listed first. -/
private theorem find_origin {β : Type} {rows : List (Vertex × β)} {m : Nat}
    {vs : Vector Vertex (m+1)} (names : rows.map Prod.fst = vs.toList) {v : Vertex}
    {row : Vertex × β} (found : rows.find? (fun row => row.1 == v) = some row) :
    ∃ i : Fin (m+1), rows[i.val]? = some row ∧ row.1 = vs[i] ∧
      (List.finRange (m+1)).find? (fun i => vs[i] == v) = some i := by
  have len : rows.length = m+1 := by simpa using congrArg List.length names
  have entry (j : Nat) (h : j < rows.length) : rows[j].1 = vs[j]'(len ▸ h) := by
    have here := List.getElem_of_eq names (by simpa using h)
    simpa using here
  obtain ⟨hit,j,h,atRow,first⟩ := List.find?_eq_some_iff_getElem.mp found
  have bound : j < m+1 := len ▸ h
  refine ⟨⟨j,bound⟩,by rw [List.getElem?_eq_getElem h,atRow],by rw [← atRow]; exact entry j h,
    List.find?_eq_some_iff_getElem.mpr ⟨?_,j,by simpa using bound,by simp,fun i hi => ?_⟩⟩
  · have here := entry j h
    rw [atRow] at here
    simpa [here] using hit
  · have here := first i hi
    rw [entry i (hi.trans h)] at here
    simpa using here

end Origins

/-! ### The stages that a question may name -/

variable {D} {m : Nat} {first : Plan m} {S : TypedDiagram r lookup first}
  (agreement : D.commutes) (images : D.PathsAllowed)

/-- The stages of the diagram itself. -/
def own : (D.positiveFamily agreement images).Entrance where
  size := n+1
  name i := plan.square.vertices.entries[i]
  stage := D.source.readings.input
  landing := plan.square.shape.graph.point
  leg i := (stay (D.source.readings.input i)).action

/-- The stages of another diagram, with its legs into this one. -/
def Legs.entrance (ls : S.Legs D) : (D.positiveFamily agreement images).Entrance where
  size := m+1
  name i := first.square.vertices.entries[i]
  stage := S.source.readings.input
  landing i := plan.square.shape.graph.point (ls.dest i)
  leg i := (ls.leg i).action

/-- Without a change of index the leg of each stage is empty. -/
def ownLegs (rows : plan.origins =
    (List.finRange (n+1)).map fun i => (plan.square.vertices.entries[i],i,[])) : D.Legs D where
  data i := ⟨i,stay _⟩
  read i := by
    have row : plan.origins[i.val]? = some (plan.square.vertices.entries[i],i,[]) := by
      rw [rows,List.getElem?_map,List.getElem?_eq_getElem
        (by rw [List.length_finRange]; exact i.isLt),List.getElem_finRange]
      rfl
    unfold legAt
    rw [row]
    simp [guard,follow]

variable (ls : S.Legs D) {way : ∀ i : plan.square.shape.graph.Index,
    i ⟶ plan.square.shape.graph.point plan.square.tip}
  (names : plan.origins.map Prod.fst = first.square.vertices.entries.toList)
  (reads : ∀ i, plan.square.shape.index.read i (plan.square.words i) = some ⟨_,way i⟩)

include names reads in
/-- The route of a question starts at the stage that the question names.
It is the leg of this stage followed by the route of the diagram. -/
theorem departs {site : Atom} {v : D.Visit} (seen : D.depart site = .ok v) :
    ∃ (i : Fin (m+1)) (start : Vertex)
      (installed : submit r lookup start.site = .ok (S.source.readings.input i))
      (hops : List Hop) (via : Passage (S.source.readings.input i) D.receiver)
      (selected : follow r lookup D.rank (destination (plan := plan)) D.receiver
        (D.source.readings.selected plan.square.tip) start (S.source.readings.input i)
          installed hops = some via),
      (ls.entrance agreement images).find site = .ok i ∧
      v = ⟨start,_,installed,hops,via,selected⟩ ∧
      via.action.val = (ls.leg i).action.val.thenMap (D.along (way (ls.image ⟨i⟩))) := by
  obtain ⟨w,j,lead,word,atSite,found,hit,routed,listed⟩ := D.selected_route seen
  obtain ⟨i,row,same,index⟩ := find_origin names found
  obtain rfl : w = v.start := vertex_eq hit
  dsimp only at same
  obtain ⟨start,input,installed,hops,via,selected⟩ := v
  dsimp only at atSite routed same index selected
  subst routed
  cases Except.ok.inj ((S.source.readings.selected i).symm.trans (same ▸ installed))
  have leg := ls.read i
  unfold legAt at leg
  rw [row] at leg
  simp only [bind,Option.bind_some,guard,same,ite_true,pure] at leg
  obtain ⟨path,going,eq⟩ := Option.bind_eq_some_iff.mp leg
  obtain ⟨q,onward,composed⟩ := D.follow_word _ word ⟨j⟩ (way ⟨j⟩) (reads ⟨j⟩) listed
  subst same
  obtain ⟨p,both,acts⟩ := follow_append (D.source.readings.selected plan.square.tip)
    (D.source.readings.selected j) onward lead _ _ installed path going
  obtain rfl : p = via := Option.some.inj (both.symm.trans selected)
  refine ⟨i,_,installed,_,p,selected,?_,rfl,?_⟩
  · unfold Positive.Family.Origins.find
    rw [atSite]
    simp only [bind,Except.bind]
    erw [index]
    rfl
  · have leads : ∀ d : Σ j, Passage (S.source.readings.input i) (D.source.readings.input j),
        d = ⟨j,path⟩ → p.action.val = d.2.action.val.thenMap
          (D.along (way (plan.square.shape.graph.point d.1))) := by
      rintro _ rfl
      exact acts.trans (congrArg _ composed)
    exact leads _ (Option.some.inj eq).symm

/-- If each entry has a second result related to the first, so has the list. -/
private theorem mapM_related {α β γ : Type} {f : α → Decode β} {g : α → Decode γ}
    {R : γ → β → Prop} (each : ∀ x b, f x = .ok b → ∃ c, g x = .ok c ∧ R c b) :
    ∀ (xs : List α) (bs : List β), xs.mapM f = .ok bs →
      ∃ cs, xs.mapM g = .ok cs ∧ List.Forall₂ R cs bs := by
  intro xs
  induction xs with
  | nil =>
    intro bs ok
    cases Except.ok.inj ok
    exact ⟨[],rfl,.nil⟩
  | cons x xs ih =>
    intro bs ok
    rw [List.mapM_cons] at ok
    obtain ⟨b,one,ok⟩ := bind_ok ok
    obtain ⟨rest,more,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    obtain ⟨c,first,fits⟩ := each x b one
    obtain ⟨cs,others,all⟩ := ih rest more
    exact ⟨c :: cs,by simp only [List.mapM_cons,first,others,bind,Except.bind]; rfl,.cons fits all⟩

include names reads in
/-- A part of a question that arrives at the common stage was read at the
stage that it names. -/
theorem part_arrives {p : Part} {a : D.Arrival} (seen : D.arrive p = .ok a) :
    let E := ls.entrance agreement images
    ∃ x, E.part p = .ok x ∧ (x.2.image (E.leg x.1)).image
      ((D.positiveFamily agreement images).action (way (E.landing x.1))) = a.moved := by
  have origin := D.arrives seen
  obtain ⟨source,visit,route,authorized,original,read,tags,named,measured⟩ := a
  obtain rfl : source = p := origin
  obtain ⟨i,start,installed,hops,via,selected,index,rfl,acts⟩ :=
    departs agreement images ls names reads route
  refine ⟨⟨i,original,tags,measured⟩,?_,QuestionContexts.Statement.ext (Subtype.ext ?_) rfl⟩
  · unfold Positive.Family.Origins.part
    rw [index]
    simp only [bind,Except.bind]
    erw [read]
    simp only
    erw [named]
    exact dite_eq_left measured
  · change _ = via.action.val.sequent original.val
    rw [acts]
    exact (OpenAction.composite_sequent ..).symm

include names reads in
/-- If the reader does not transport a question as a whole, it has no
single origin in this diagram. -/
theorem not_whole {input : InquiryForm} (seen : D.direct input = .ok none) :
    (ls.entrance agreement images).whole input = .ok none := by
  unfold direct at seen
  unfold Positive.Family.Origins.whole
  split at seen
  · split at seen
    · rename_i same
      obtain ⟨v,atSite,seen⟩ := bind_ok seen
      split at seen
      · split at seen
        · obtain ⟨ask,_,seen⟩ := bind_ok seen
          dsimp only at seen
          split at seen <;> cases seen
        · rename_i repeated
          obtain ⟨i,start,installed,hops,via,selected,index,rfl,_⟩ :=
            departs agreement images ls names reads atSite
          subst same
          simp only [ite_true,index,bind,Except.bind]
          exact ite_eq_right repeated
      · cases seen
    · rename_i differ
      exact ite_eq_right differ
  · rename_i other
    split
    · exact absurd rfl (other _ _ _ _ _ _)
    · rfl

include names reads in
/-- A question with a single origin is transported as it was read there. -/
theorem whole_arrives {input : InquiryForm} {a : Request D.receiver}
    (seen : D.direct input = .ok (some a)) :
    let E := ls.entrance agreement images
    ∃ w, E.whole input = .ok (some w) ∧ E.Arrives way w a.val := by
  intro E
  obtain ⟨s,t,x,u,y,rfl,v,ask,atSite,_,distinct,read,image⟩ := D.at_origin seen
  obtain ⟨i,start,installed,hops,via,selected,index,rfl,acts⟩ :=
    departs agreement images ls names reads atSite
  let ask : (E.stage i).Claim := ask
  have found : E.find s = .ok i := index
  have distinct : (pathNames (E.stage i).program t x u y).Nodup := distinct
  have read : Questions.between (E.stage i).program t x u y = .ok ask := read
  have eq : a.val = ((D.positiveFamily agreement images).action (way (E.landing i))).claim
      ((E.leg i).claim ask) := by
    rw [image]
    refine Subtype.ext ?_
    change via.action.val.sequent ask.val = _
    rw [acts]
    exact OpenAction.composite_sequent ..
  refine ⟨.whole i ask,?_,eq ▸ Positive.Family.Entrance.Arrives.whole (E := E) (r := way) i ask⟩
  unfold Positive.Family.Origins.whole
  simp only [ite_true,found,bind,Except.bind]
  refine (ite_eq_left distinct).trans ?_
  rw [read]
  rfl

include names reads in
/-- A question that the search receives was read at the stages it names. -/
theorem read_written {J : Atom} {a : Request D.receiver} (seen : D.receive J = .ok a) :
    let E := ls.entrance agreement images
    ∃ w, E.read J = .ok w ∧ E.Arrives way w a.val := by
  intro E
  obtain ⟨input,parsed,seen⟩ := bind_ok seen
  obtain ⟨answer,straight,seen⟩ := bind_ok seen
  cases answer with
  | some b =>
    cases Except.ok.inj seen
    obtain ⟨w,one,arrives⟩ := whole_arrives agreement images ls names reads straight
    refine ⟨w,?_,arrives⟩
    unfold Positive.Family.Origins.read
    rw [parsed]
    simp only [bind,Except.bind]
    rw [one]
    rfl
  | none =>
    obtain ⟨group,gathered,_,combined,_⟩ := D.assembled seen
    obtain ⟨items,arrived,collected⟩ := bind_ok gathered
    obtain ⟨xs,readAll,moved⟩ := mapM_related
      (fun p b h => part_arrives agreement images ls names reads h) _ _ arrived
    refine ⟨.parts xs,?_,.parts ?_⟩
    · unfold Positive.Family.Origins.read
      rw [parsed]
      simp only [bind,Except.bind]
      rw [not_whole agreement images ls names reads straight]
      simp only
      erw [readAll]
      rfl
    · have same : E.received (fun i => way (E.landing i)) xs = items.map Arrival.moved := by
        clear readAll arrived collected
        induction moved with
        | nil => rfl
        | cons h _ ih => exact congrArg₂ List.cons h ih
      rw [same]
      exact Assembly.combined collected combined

include names reads in
theorem batch_written {q : Atom} {qs : List (Request D.receiver)} (seen : D.batch q = .ok qs) :
    let E := ls.entrance agreement images
    ∃ ws, E.batch q = .ok ws ∧ List.Forall₂ (fun w a => E.Arrives way w a.val) ws qs :=
  mapM_related (fun _ _ h => read_written agreement images ls names reads h) _ _ seen

/-- No question of a file is about a single step. -/
theorem never_step {J : Atom} {a : Request D.receiver} (seen : D.receive J = .ok a) (x y) :
    Motion.observe a.val.val ≠ .step x y := by
  obtain ⟨input,_,origin | ⟨group,_,_,combined,_⟩⟩ := D.received seen
  · obtain ⟨_,_,_,_,_,_,v,ask,_,_,_,read,image⟩ := origin
    obtain ⟨_,_,path⟩ := Questions.path_shape read
    rw [image,ActionOf.shape,path]
    exact nofun
  · cases input with
    | between =>
      obtain ⟨_,_,_,_,_,_,_,_,_,eq⟩ := Assembly.endpoints combined
      rw [eq]
      exact nofun
    | judgment =>
      obtain ⟨_,_,_,_,_,_,_,eq⟩ := Assembly.judgment_order combined
      rw [eq]
      exact nofun

#print axioms compile_strict
#print axioms follow_word
#print axioms batch_written

end TypedDiagram

/-! ### Questions of a file -/

namespace Problem

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {q : Inquiry}
  (p : Problem r lookup q)

/-- The stages that a question of the file may name. If the index is
changed, they are the stages of the diagram that is moved. -/
def entrance (agreement : p.diagram.commutes) (images : p.diagram.PathsAllowed) :
    (p.diagram.positiveFamily agreement images).Entrance :=
  match p.change with
  | .ok (some c) => c.legs.entrance agreement images
  | _ => TypedDiagram.own agreement images

/-- Each question of the file can be read at the stages that it names, and
the search receives the question that arrives from there. -/
theorem arrive {qs : p.Batch} (ok : p.read = .ok qs) (images : p.diagram.PathsAllowed)
    {way : ∀ i : p.plan.square.shape.graph.Index,
      i ⟶ p.plan.square.shape.graph.point p.plan.square.tip}
    (reads : ∀ i, p.plan.square.shape.index.read i (p.plan.square.words i) = some ⟨_,way i⟩) :
    ∃ ws, (p.entrance (p.accepted ok).1 images).batch q.question = .ok ws ∧
      List.Forall₂ (fun w a => (p.entrance (p.accepted ok).1 images).Arrives way w a.val)
        ws qs := by
  have batch := (p.accepted ok).2.1
  have changed : ∃ c, p.change = .ok c := by
    have ok := ok
    unfold read at ok
    split at ok
    · obtain ⟨c,done,_⟩ := bind_ok ok
      exact ⟨c,done⟩
    · contradiction
  obtain ⟨c,done⟩ := changed
  unfold entrance
  rw [done]
  cases c with
  | none =>
    have plain (a b c) : p.raw ≠ .expression [.symbol "along",a,b,c] := by
      intro written
      obtain ⟨c,other⟩ := p.reindexed ok written
      cases Except.ok.inj (done.symm.trans other)
    obtain ⟨_,rows⟩ := TypedDiagram.own_origins p.parsed plain
    have names : p.plan.origins.map Prod.fst = p.plan.square.vertices.entries.toList := by
      rw [rows,List.map_map]
      refine List.ext_getElem (by simp) fun i _ _ => ?_
      simp
    exact TypedDiagram.batch_written _ images (TypedDiagram.ownLegs rows) names reads batch
  | some c =>
    obtain ⟨legs,target,written⟩ := c.written
    obtain ⟨m,d,source,names⟩ := TypedDiagram.moved_origins (by rw [← written]; exact p.parsed)
    have plain (a b e) : c.source.raw ≠ .expression [.symbol "along",a,b,e] := by
      intro along
      rw [along] at source
      cases source
    obtain ⟨same,_⟩ := TypedDiagram.own_origins c.source.parsed plain
    cases Except.ok.inj (source.symm.trans same)
    exact TypedDiagram.batch_written _ images c.legs names reads batch

/-- What holds of every question that the search receives holds of every
question as it is written, and conversely. The property may be truth in a
limit of the stages, or any other that interpretations do not change. -/
theorem as_written {qs : p.Batch} (ok : p.read = .ok qs) (images : p.diagram.PathsAllowed) :
    let s := p.diagram.positiveFamily (p.accepted ok).1 images
    let E := p.entrance (p.accepted ok).1 images
    ∃ ws, E.batch q.question = .ok ws ∧
      ∀ H : ∀ k, (s.input k).Claim → Prop, s.Invariant H →
        ((∀ i : Fin qs.length, H p.site.val (qs.get i).val) ↔ ∀ w ∈ ws, E.Satisfies H w) := by
  intro s E
  obtain ⟨way,reads,cone⟩ := p.plan.square.legs p.diagram.source.cone
  obtain ⟨ws,read,all⟩ := p.arrive ok images reads
  refine ⟨ws,read,fun H same => ?_⟩
  have each : List.Forall₂ (fun w (a : TypedDiagram.Request p.diagram.receiver) =>
      (E.Satisfies H w ↔ H p.site.val a.val)) ws qs :=
    all.imp fun _ _ here => Positive.Family.Entrance.satisfies_iff p.plan.square.shape.graph.free
      cone same here
  clear all read
  constructor
  · intro holds w mem
    obtain ⟨j,h,rfl⟩ := List.getElem_of_mem mem
    have h' : j < qs.length := each.length_eq ▸ h
    exact ((List.forall₂_iff_get.mp each).2 j h h').mpr (holds ⟨j,h'⟩)
  · intro holds i
    have h : i.val < ws.length := lt_of_lt_of_eq i.isLt each.length_eq.symm
    exact ((List.forall₂_iff_get.mp each).2 i.val h i.isLt).mp (holds _ (List.get_mem ws ⟨i.val,h⟩))

/-- The search decides whether the questions of the file, as they are
written, are true in the limit of the positive facts. Each answer comes
from one run at one stage. -/
theorem compile_written {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat} (yes : p.verified k)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) :
    let d := p.plan.square
    let P := d.shape.index
    let free := d.shape.graph.free
    let s := p.diagram.positiveFamily (p.accepted ok).1 (p.images yes)
    let F := (s.whole free (d.supported p.diagram.source.cone)).F
    let origin := fun _ : Fin qs.length => p.site
    let claim := fun i : Fin qs.length => (qs.get i).val
    let E := p.entrance (p.accepted ok).1 (p.images yes)
    ∃ ws, E.batch q.question = .ok ws ∧
      let holds := ∀ w ∈ ws, E.Satisfies (fun k q => (InferenceTheory.ambient F).Holds
        (InferenceTheory.inject F (P.project.obj k) q)) w
      ((∃ rank, s.search free d.shape.objects d.shape.nonempty d.shape.edges origin claim rank) ↔
        holds) ∧
      (holds ↔ ∃ z word legs, P.Certified d.shape.objects.toFinset d.shape.edges z word legs ∧
        load r lookup d.vertices.entries[z.name].site = .ok (s.input z).stage ∧
        (s.input z).Witnessed ∧ (p.diagram.stage z).executePlans X a prior
          (fun i => (p.diagram.path (legs _ p.site.property)).claim (claim i))) := by
  obtain ⟨ws,read,same⟩ := p.as_written ok (p.images yes)
  obtain ⟨found,run⟩ := p.compile ok yes X a prior
  have here := same _ (Positive.Family.facts_invariant p.plan.square.shape.graph.free
    (p.plan.square.supported p.diagram.source.cone))
  exact ⟨ws,read,found.trans here,here.symm.trans run⟩

/-- No question of a file is about a single step. -/
theorem never_step {qs : p.Batch} (ok : p.read = .ok qs) (i : Fin qs.length) (x y) :
    Motion.observe (qs.get i).val.val ≠ .step x y := by
  obtain ⟨len,each⟩ := p.diagram.ordered (p.accepted ok).2.1
  obtain ⟨a,there,seen⟩ := each i.val (lt_of_lt_of_eq i.isLt len)
  have same : qs.get i = a :=
    Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans there)
  rw [same]
  exact TypedDiagram.never_step seen x y

/-- Path answers of the common stage compose from the first state of each
question, by the sort of that state. -/
def composable (qs : p.Batch) : Bool :=
  qs.all fun q => p.diagram.receiver.program.composable q.val

theorem composable_of_test {qs : p.Batch} (yes : p.composable qs) (i : Fin qs.length) :
    p.diagram.receiver.program.Composable (qs.get i).val :=
  Program.composable_of_test p.diagram.receiver.stage.formed
    (List.all_eq_true.mp yes _ (List.get_mem qs i))

/-- If each arrow acts on open derivations, the search decides whether the
rules of all stages prove the questions of the file as they are written.
No image of a rule has to be given. For a question about a path, the
answers of the common stage have to compose from its first state. -/
theorem rules_written {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat}
    (given : p.diagram.allLinks Receiving.openAt k)
    (sorts : ∀ i : Fin qs.length, p.diagram.receiver.program.Composable (qs.get i).val)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) :
    let d := p.plan.square
    let P := d.shape.index
    let free := d.shape.graph.free
    let certs := d.supported p.diagram.source.cone
    let strict : p.diagram.Strict := p.diagram.open_actions given
    let s := p.diagram.positiveFamily (p.accepted ok).1 (p.diagram.strict_allowed strict)
    let opens : s.Open := p.diagram.open_family strict (p.accepted ok).1
    let origin := fun _ : Fin qs.length => p.site
    let claim := fun i : Fin qs.length => (qs.get i).val
    let E := p.entrance (p.accepted ok).1 (p.diagram.strict_allowed strict)
    ∃ ws, E.batch q.question = .ok ws ∧
      let holds := ∀ w ∈ ws, E.Satisfies (fun _ q =>
        (Positive.Family.ruleLimit opens free certs).Holds
          (Positive.Family.placed opens free certs q)) w
      ((∃ rank, s.search free d.shape.objects d.shape.nonempty d.shape.edges origin claim rank) ↔
        holds) ∧
      (holds ↔ ∃ z word legs, P.Certified d.shape.objects.toFinset d.shape.edges z word legs ∧
        load r lookup d.vertices.entries[z.name].site = .ok (s.input z).stage ∧
        (s.input z).Witnessed ∧ (p.diagram.stage z).executePlans X a prior
          (fun i => (p.diagram.path (legs _ p.site.property)).claim (claim i))) := by
  intro d P free certs strict s opens origin claim E
  obtain ⟨way,reads,cone⟩ := d.legs p.diagram.source.cone
  obtain ⟨_,_,all⟩ := p.arrive ok (p.diagram.strict_allowed strict) reads
  obtain ⟨ws,read,same⟩ := p.as_written ok (p.diagram.strict_allowed strict)
  obtain ⟨found,run⟩ := p.diagram.correspondence (p.diagram.strict_allowed strict)
    (p.accepted ok).1 p.diagram.source.cone X a prior origin claim (fun i => (qs.get i).property)
  have here := Iff.trans (forall_congr' fun i : Fin qs.length => by
    have h := lt_of_lt_of_eq i.isLt all.length_eq.symm
    have fixed := ((List.forall₂_iff_get.mp all).2 i.val h i.isLt).fixed free cone
    exact (Positive.Family.agree_at_tip free certs opens cone fixed (qs.get i).property
      (p.never_step ok i) (sorts i)).symm)
    (same _ (Positive.Family.rules_invariant free certs opens))
  exact ⟨ws,read,found.trans here,here.symm.trans run⟩

#print axioms as_written
#print axioms compile_written
#print axioms rules_written

end Problem
end Mettapedia.GSLT.FamilyInterpretation
