module

public import Mettapedia.GSLT.Compilation.Correctness.DependentInference
public import Mettapedia.CategoryTheory.IndExtensionColimits

/-!
# Direct interpretations of dependent programs and their executions

Composition substitutes each receiving argument in the intermediate
rule telescope. The comparison descends through fresh parameters and
hypotheses, preserving the order of every child request.

Two successive transfers and the direct transfer give identical
final logs when they use the same final formation search level.
At different levels their operational instructions still agree.

At the ind-category the observed script keeps the full request, rule
indices, substitutions and citations. It forgets the choice of local
formation certificates. Its conclusion is a natural map to the public
inference system. The image consists exactly of the judgments derivable
in the filtered realization.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Hosting.Premises.ReturnReplay (Move)

variable {L K J : Language} {ds ts us : Signature} {n m k : Nat}

namespace Templates

variable (f : Templates ds ts) (g : Templates ts us)

theorem calls_compose {τ : Assignment m n} {ρ : Assignment k m}
    {a : Call ds n} {b : Call ts m} {c : Call us k}
    (first : f.call a = b.atSub τ) (second : g.call b = c.atSub ρ) :
    (f.thenMap g).call a = c.atSub (g.apply τ ρ) := by
  rw [composite,first,g.agrees second]

theorem conditions_compose {τ : Assignment m n} {ρ : Assignment k m}
    {a : Condition ds n} {b : Condition ts m} {c : Condition us k}
    (first : f.compares τ a b) (second : g.compares ρ b c) :
    (f.thenMap g).compares (g.apply τ ρ) a c := by
  induction a generalizing m k with
  | claim =>
    cases b <;> try contradiction
    cases c <;> try contradiction
    exact decide_eq_true (calls_compose f g (of_decide_eq_true first) (of_decide_eq_true second))
  | fresh _ x w ps ih =>
    cases b with
    | fresh _ y v qs =>
      cases c with
      | fresh _ z u rs =>
        rw [compares] at first second
        split at first <;> try contradiction
        rename_i eq
        subst v
        split at second <;> try contradiction
        rename_i eq
        subst u
        obtain ⟨dom,rest⟩ := Bool.and_eq_true_iff.mp first
        obtain ⟨dom',rest'⟩ := Bool.and_eq_true_iff.mp second
        rw [compares,dite_eq_left rfl,Bool.and_eq_true,List.all_eq_true]
        refine ⟨decide_eq_true ?_,fun i hi => ?_⟩
        · change x.mapConst (fun a => g.names (f.names a)) = _
          rw [← Tm.mapConst_mapConst,of_decide_eq_true dom,Tm.mapConst_subst,
            of_decide_eq_true dom',subst_comp]
          rfl
        · rw [← g.lift_apply]
          exact ih i (List.all_eq_true.mp rest i hi) (List.all_eq_true.mp rest' i hi)
      | _ => contradiction
    | _ => contradiction
  | assuming x w ps ih =>
    cases b with
    | assuming y v qs =>
      cases c with
      | assuming z u rs =>
        rw [compares] at first second
        split at first <;> try contradiction
        rename_i eq
        subst v
        split at second <;> try contradiction
        rename_i eq
        subst u
        obtain ⟨dom,rest⟩ := Bool.and_eq_true_iff.mp first
        obtain ⟨dom',rest'⟩ := Bool.and_eq_true_iff.mp second
        rw [compares,dite_eq_left rfl,Bool.and_eq_true,List.all_eq_true]
        exact ⟨decide_eq_true (calls_compose f g (of_decide_eq_true dom) (of_decide_eq_true dom')),
          fun i hi => ih i (List.all_eq_true.mp rest i hi) (List.all_eq_true.mp rest' i hi)⟩
      | _ => contradiction
    | _ => contradiction

theorem premises_compose {τ : Assignment m n} {ρ : Assignment k m}
    {as : List (Condition ds n)} {bs : List (Condition ts m)} {cs : List (Condition us k)}
    (first : f.premises τ as bs) (second : g.premises ρ bs cs) :
    (f.thenMap g).premises (g.apply τ ρ) as cs := by
  induction as generalizing bs cs with
  | nil => cases bs <;> cases cs <;> first | rfl | contradiction
  | cons a as ih =>
    cases bs <;> try contradiction
    cases cs <;> try contradiction
    obtain ⟨hd,tl⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨hd',tl'⟩ := Bool.and_eq_true_iff.mp second
    exact Bool.and_eq_true_iff.mpr ⟨f.conditions_compose g hd hd',ih tl tl'⟩

end Templates

namespace Direct

variable (d : Direct L K) (e : Direct K J)

def compose : Direct L J where
  templates := d.templates.thenMap e.templates
  image i := ⟨(e.image (d.image i).position).position,
    e.templates.apply (d.image i).arguments (e.image (d.image i).position).arguments⟩

theorem approved_comp (a : d.Approved) (b : e.Approved) : (d.compose e).Approved := by
  refine ⟨a.typed.compose b.typed,?_,?_⟩
  · intro test member
    obtain ⟨i,_,belongs⟩ := List.mem_flatMap.mp member
    have old : Valid K.entry ((d.image i).checks d.templates) :=
      fun c h => a.instances c (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,h⟩)
    have later : Valid J.entry ((e.image (d.image i).position).checks e.templates) :=
      fun c h => b.instances c (List.mem_flatMap.mpr ⟨_,List.mem_finRange _,h⟩)
    obtain ⟨formed,typed⟩ := (slots_iff _ _ _ _).mp old
    have after := ((slots_iff _ _ _ _).mp later).2
    have moved := typed.mapConst b.typed.constants
    have opened := formed.mapConst b.typed.constants
    rw [Ctx.mapConst_mapConst] at moved opened
    exact (slots_iff ..).mpr ⟨opened,typedSubstitution after moved⟩ test belongs
  · apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨head,children⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp a.compared i hi)
    obtain ⟨head',children'⟩ := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp b.compared (d.image i).position (List.mem_finRange _))
    exact Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (d.templates.calls_compose e.templates (of_decide_eq_true head)
        (of_decide_eq_true head')),d.templates.premises_compose e.templates children children'⟩

#print axioms approved_comp

theorem arguments_comp {i j : Nat} (σ : Assignment n m) (τ : Assignment i n) (ρ : Assignment j i) :
    (d.templates.thenMap e.templates).apply σ (e.templates.apply τ ρ) =
      e.templates.apply (d.templates.apply σ τ) ρ := by
  funext u
  simp only [Templates.apply,subst_comp,Templates.arguments]
  congr 1
  funext j
  simp only [Templates.arguments,Templates.apply,Tm.mapConst_subst]
  congr 1
  funext i
  simp only [Templates.arguments,Templates.thenMap,Tm.mapConst_mapConst]

theorem citation_comp (c : Citation L) :
    (d.compose e).citation c = e.citation (d.citation c) := by
  have calls (j : Nat) (hs : List (Call L.judgments j)) :
      hs.map (d.templates.thenMap e.templates).call = (hs.map d.templates.call).map e.templates.call := by
    rw [List.map_map]
    exact List.map_congr_left (fun x _ => d.templates.composite e.templates x)
  cases c with
  | hypothesis Γ hs i =>
    simp only [citation,compose,Ctx.mapConst_mapConst]
    congr 1
    · exact calls _ hs
    · exact (Fin.heq_ext_iff (congrArg List.length (calls _ hs))).mpr rfl
  | rule i Γ hs σ =>
    simp only [citation,compose,Ctx.mapConst_mapConst,calls,arguments_comp]
    rfl

/-- Retain all the operational choices, including the complete rule
instance, ambient substitution and ordered citations. Only the local
formation justifications of a ticket are forgotten. -/
abbrev Action (L : Language) := Move (Request L.judgments) Unit (Citation L)

def visible : Instruction L → Action L
  | .enter t => .enter t.citation
  | .test => .test
  | .push q => .push q
  | .cite n q u => .cite n q u
  | .pop u => .pop u
  | .yield u => .yield u

def change : Action L → Action K
  | .enter c => .enter (d.citation c)
  | .test => .test
  | .push q => .push (d.templates.request q)
  | .cite n q u => .cite n (d.templates.request q) u
  | .pop u => .pop u
  | .yield u => .yield u

theorem change_comp (x : Action L) :
    (d.compose e).change x = e.change (d.change x) := by
  cases x with
  | enter c => exact congrArg Move.enter (d.citation_comp e c)
  | _ => simp only [change,compose,Templates.composite_request]

theorem visible_move {rank : ℕ} {m : Instruction L} {v : Instruction K}
    (moved : d.move rank m = some v) : visible v = d.change (visible m) := by
  cases m with
  | enter t =>
    obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp moved
    exact congrArg Move.enter (d.issued h).1
  | _ => cases moved; rfl

theorem visible_transport {rank : ℕ} {log : Record L} {out : Record K}
    (moved : d.transport rank log = some out) :
    out.map visible = (log.map visible).map d.change := by
  have pairs := List.mapM_eq_some_iff_forall₂.mp moved
  clear moved
  induction pairs with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,d.visible_move h,ih]

theorem commutes {x : Record L} {y : Record K} {z w : Record J} {i j k : ℕ}
    (first : d.transport i x = some y) (second : e.transport j y = some z)
    (direct : (d.compose e).transport k x = some w) :
    z.map visible = w.map visible := by
  rw [e.visible_transport second,d.visible_transport first,(d.compose e).visible_transport direct]
  simp only [List.map_map,Function.comp_def,change_comp]

#print axioms commutes

theorem move_square {m : Instruction L} {v : Instruction K} {rank : ℕ}
    (sent : d.move rank m = some v) (r : ℕ) :
    e.move r v = (d.compose e).move r m := by
  cases m with
  | enter t =>
    obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp sent
    have equal : e.citation u.citation = (d.compose e).citation t.citation := by
      rw [(d.issued h).1,citation_comp]
    exact congrArg (fun c : Citation J => Option.map (Move.enter (Request := Request J.judgments) (Value := Unit))
      (do return (⟨c,← resolveChecks J.entry (activate J c).obligations.checks r⟩ : Ticket J))) equal
  | _ => cases sent; simp only [move,compose,Templates.composite_request]

/-- At the same receiving level, both executions reconstruct identical
final typing evidence, even if the intermediate replay used a different
level. This is equality on the whole log. -/
theorem square {x : Record L} {y : Record K} {rank : ℕ}
    (first : d.transport rank x = some y) (r : ℕ) :
    e.transport r y = (d.compose e).transport r x := by
  have pairs := List.mapM_eq_some_iff_forall₂.mp first
  clear first
  unfold transport
  induction pairs with
  | nil => rfl
  | cons h _ ih => rw [List.mapM_cons,List.mapM_cons,d.move_square e h,ih]

theorem transfer_iff (r : ℕ) (q : Request L.judgments)
    (source : Receipts L.declarations) (target : Receipts K.declarations)
    (x : Record L) (y : Record K) :
    d.transfer r q source target x = some y ↔
      accept L q source x ∧ d.check r ∧ d.transport r x = some y ∧
        accept K (d.templates.request q) target y := by
  simp [transfer,Option.bind_eq_some_iff]

/-- One rank suffices simultaneously for both steps and the direct
interpretation. The final target is checked against the mapped caller
and the actual final record is the same along either route. -/
theorem transfer_square (first : d.Approved) (second : e.Approved)
    {q : Request L.judgments} {start : Receipts L.declarations}
    {middle : Receipts K.declarations} {last : Receipts J.declarations}
    {x : Record L} (given : accept L q start x)
    (valid : replay K.entry K.declarations middle)
    (ready : replay J.entry J.declarations last) :
    ∃ k, ∀ n ≥ k, ∃ y z,
      d.transfer n q start middle x = some y ∧
      e.transfer n (d.templates.request q) middle last y = some z ∧
      (d.compose e).transfer n q start last x = some z := by
  have formed : Formed K := (DependentJudgments.verified K).mp ⟨_,valid⟩
  obtain ⟨a,left⟩ := d.transfer_complete first given valid
  obtain ⟨b,rest⟩ := (e.check_iff formed).mp second
  obtain ⟨c,both⟩ := (d.compose e).transfer_complete (d.approved_comp e first second) given ready
  refine ⟨max a (max b c),fun n h => ?_⟩
  obtain ⟨y,hit⟩ := left n (by omega)
  obtain ⟨z,done⟩ := both n (by omega)
  refine ⟨y,z,hit,(e.transfer_iff ..).mpr ?_,done⟩
  obtain ⟨_,_,sent,accepted⟩ := (d.transfer_iff ..).mp hit
  obtain ⟨_,_,actual,checked⟩ := ((d.compose e).transfer_iff ..).mp done
  refine ⟨accepted,rest n (by omega),(d.square e sent n).trans actual,?_⟩
  change accept J ((d.templates.thenMap e.templates).request q) last z = true at checked
  rwa [Templates.composite_request] at checked

#print axioms square
#print axioms transfer_square

theorem call_self (q : Call ds n) : q.atSub ids = q := by
  cases q
  simp [Call.atSub,subst_ids]

theorem same_condition (p : Condition ds n) :
    (Templates.identity ds).compares ids p p := by
  induction p with
  | claim =>
    rw [Templates.compares,Templates.identity_call,call_self]
    simp
  | fresh _ _ _ _ ih =>
    rw [Templates.compares,dite_eq_left rfl,Bool.and_eq_true,List.all_eq_true,liftSub_ids]
    exact ⟨decide_eq_true (by simp [Templates.identity]),fun i _ => ih i⟩
  | assuming _ _ _ ih =>
    rw [Templates.compares,dite_eq_left rfl,Bool.and_eq_true,List.all_eq_true]
    exact ⟨decide_eq_true (by rw [Templates.identity_call,call_self]),fun i _ => ih i⟩

theorem same_premises (ps : List (Condition ds n)) :
    (Templates.identity ds).premises ids ps ps := by
  induction ps with
  | nil => rfl
  | cons p _ ih => exact Bool.and_eq_true_iff.mpr ⟨same_condition p,ih⟩

def identity (L : Language) : Direct L L :=
  ⟨Templates.identity L.judgments,fun i => ⟨i,ids⟩⟩

theorem approved_identity (formed : Formed L) : (identity L).Approved := by
  refine ⟨Typed.identity L,?_,List.all_eq_true.mpr (fun i _ => ?_)⟩
  · intro test member
    obtain ⟨i,_,belongs⟩ := List.mem_flatMap.mp member
    have old := formed.instructions _ (List.get_mem L.instructions i)
    simp only [identity, Image.checks,Templates.identity,Ctx.mapConst_id] at belongs
    exact old test (List.mem_append_left _ (List.mem_append_left _ belongs))
  · change ((decide ((Templates.identity L.judgments).call (atIndex L i).conclusion =
      (atIndex L i).conclusion.atSub ids)) &&
      (Templates.identity L.judgments).premises ids (atIndex L i).premises (atIndex L i).premises) = true
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by rw [Templates.identity_call,call_self]),same_premises _⟩

theorem identity_left : (identity L).compose d = d := by
  have same : ((identity L).compose d).image = d.image := by
    funext i
    change Image.mk _ (d.templates.apply ids (d.image i).arguments) = d.image i
    have eq : d.templates.arguments (ids (n := (atIndex L i).size)) = ids := rfl
    have args : d.templates.apply ids (d.image i).arguments = (d.image i).arguments := by
      funext j
      simp only [Templates.apply,eq,subst_ids]
    exact congrArg (Image.mk (d.image i).position) args
  exact (by cases d; simp_all [compose,identity,Templates.identity_left])

theorem identity_right : d.compose (identity K) = d := by
  have same : (d.compose (identity K)).image = d.image := by
    funext i
    change Image.mk _ ((Templates.identity K.judgments).apply (d.image i).arguments ids) = d.image i
    have args : (Templates.identity K.judgments).apply (d.image i).arguments ids =
        (d.image i).arguments := by
      funext j
      exact Tm.mapConst_id _
    exact congrArg (Image.mk (d.image i).position) args
  exact (by cases d; simp_all [compose,identity,Templates.identity_right])

theorem assoc {M : Language} (g : Direct J M) :
    (d.compose e).compose g = d.compose (e.compose g) := by
  unfold compose
  congr 1
  · exact Templates.associative ..
  · funext i
    simp only [arguments_comp]

theorem citation_id (c : Citation L) : (identity L).citation c = c := by
  have calls (j : ℕ) (hs : List (Call L.judgments j)) :
      hs.map (Templates.identity L.judgments).call = hs :=
    (List.map_congr_left (g := id) (fun x _ => Templates.identity_call x)).trans (List.map_id _)
  cases c with
  | hypothesis Γ hs i =>
    simp only [citation,identity,Templates.identity,Ctx.mapConst_id]
    congr 1
    · exact calls _ hs
    · exact (Fin.heq_ext_iff (congrArg List.length (calls _ hs))).mpr rfl
  | rule i Γ hs σ =>
    have args : (Templates.identity L.judgments).apply σ (ids (n := (atIndex L i).size)) = σ :=
      funext fun _ => Tm.mapConst_id _
    simp only [citation,identity,Templates.identity,Ctx.mapConst_id]
    congr 1
    · exact calls _ hs

theorem change_id (x : Action L) : (identity L).change x = x := by
  cases x with
  | enter c => exact congrArg Move.enter (citation_id c)
  | _ => simp only [change,identity,Templates.identity_request]

open _root_.CategoryTheory

/-- A direct arrow remembers its chosen rule positions and template
substitutions, in addition to the action on the public judgments. -/
structure Stage where
  publicStage : Public.Stage

abbrev Stage.lang (x : Stage) := x.publicStage.language

instance : Category Stage where
  Hom X Y := {d : Direct X.lang Y.lang // d.Approved}
  id X := ⟨identity X.lang,approved_identity X.publicStage.checked⟩
  comp a b := ⟨a.val.compose b.val,a.val.approved_comp b.val a.property b.property⟩
  id_comp a := Subtype.ext a.val.identity_left
  comp_id a := Subtype.ext a.val.identity_right
  assoc a b c := Subtype.ext (a.val.assoc b.val c.val)

def underlying : Stage ⥤ Public.Stage where
  obj := Stage.publicStage
  map a := ⟨a.val.templates,a.val.realizes a.property.typed a.property.instances a.property.compared⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- A visible execution records all rule and hypothesis citations.
Membership requires a successful full replay at this stage. -/
def Scripts (X : Stage) :=
  {z : Request X.lang.judgments × List (Action X.lang) //
    ∃ log, review X.lang #[] z.1 log ∧ log.map visible = z.2}

variable {X Y Z : Stage}

def push (a : X ⟶ Y) (x : Scripts X) : Scripts Y :=
  ⟨(a.val.templates.request x.val.1,x.val.2.map a.val.change),by
    obtain ⟨log,ok,eq⟩ := x.property
    obtain ⟨k,ready⟩ := a.val.reconstruct a.property ok
    obtain ⟨output,seen,valid⟩ := ready k le_rfl
    exact ⟨output,by simpa [bookMap] using valid,
      (a.val.visible_transport seen).trans (congrArg (List.map a.val.change) eq)⟩⟩

def executions : Stage ⥤ Type where
  obj := Scripts
  map a := TypeCat.ofHom (push a)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Subtype.ext (Prod.ext (Templates.identity_request _) ?_)
    change x.val.2.map (identity X.lang).change = x.val.2
    exact (List.map_congr_left (g := id) (fun t _ => change_id t)).trans (List.map_id _)
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Subtype.ext (Prod.ext (a.val.templates.composite_request b.val.templates _) ?_)
    change _ = (x.val.2.map a.val.change).map b.val.change
    rw [List.map_map]
    exact List.map_congr_left fun t _ => a.val.change_comp b.val t

#print axioms executions
#print axioms underlying

open Mettapedia.CategoryTheory (IndDiagram)
open _root_.CategoryTheory.Limits

abbrev theory := underlying ⋙ Public.systems

theorem Scripts.derives (x : Scripts X) : Derives X.lang x.val.1 := by
  obtain ⟨log,ok,_⟩ := x.property
  have empty : Hosting.Premises.ReturnReplay.Results.Valid (machine X.lang) #[] := by
    intro i r v h
    simp at h
  exact (review_iff X.lang empty x.val.1).mp ⟨log,ok⟩

def result (x : Scripts X) : Public.Fact X.lang := ⟨x.val.1,x.derives.root⟩

def conclusion : executions ⟶ theory ⋙ InferenceTheory.judgments where
  app X := TypeCat.ofHom (result (X := X))
  naturality := by
    intro A B a
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext rfl

theorem realized (X : Stage) (x : Public.Fact X.lang) :
    (theory.obj X).Holds x ↔ ∃ script : Scripts X, result script = x := by
  rw [show (theory.obj X).Holds x ↔ Derives X.lang x.val from Public.closed_iff X.lang x]
  constructor
  · intro p
    obtain ⟨_,log,ok⟩ := (accept_iff X.lang x.val).mpr ⟨X.publicStage.checked,p⟩
    exact ⟨⟨(x.val,log.map visible),log,(Bool.and_eq_true_iff.mp ok).2,rfl⟩,Subtype.ext rfl⟩
  · rintro ⟨s,rfl⟩
    exact s.derives

noncomputable section

abbrev records : Ind Stage ⥤ Type := IndDiagram.extend executions (IndDiagram.canonical _)

variable {D E : IndDiagram Stage}

abbrev semantic (D : IndDiagram Stage) := InferenceTheory.ambient (D.F ⋙ theory)

def observed (D : IndDiagram Stage) :
    colimit (D.F ⋙ executions) → (semantic D).Judgment :=
  colimMap (Functor.whiskerLeft D.F conclusion)

theorem observed_at (i : D.I) (x : Scripts (D.F.obj i)) :
    observed D (colimit.ι (D.F ⋙ executions) i x) =
      InferenceTheory.inject (D.F ⋙ theory) i (result x) :=
  ConcreteCategory.congr_hom (ι_colimMap (Functor.whiskerLeft D.F conclusion) i) x

theorem at_limit (D : IndDiagram Stage) (x : (semantic D).Judgment) :
    (semantic D).Holds x ↔ ∃ z, observed D z = x := by
  constructor
  · intro h
    obtain ⟨i,a,rfl⟩ := Types.jointly_surjective _ (colimit.isColimit
      ((D.F ⋙ theory) ⋙ InferenceTheory.judgments)) x
    obtain ⟨j,u,proved⟩ := (InferenceTheory.holds_iff (D.F ⋙ theory) (i := i) a).mp h
    obtain ⟨s,e⟩ := (realized (D.F.obj j) _).mp proved
    exact ⟨_,(observed_at j s).trans ((congrArg (InferenceTheory.inject (D.F ⋙ theory) j) e).trans
      (InferenceTheory.along (D.F ⋙ theory) u a))⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨i,s,rfl⟩ := Types.jointly_surjective _ (colimit.isColimit (D.F ⋙ executions)) z
    erw [observed_at]
    apply (InferenceTheory.holds_iff (D.F ⋙ theory) (i := i) _).mpr
    refine ⟨i,𝟙 _,?_⟩
    erw [(D.F ⋙ theory).map_id]
    exact (realized (D.F.obj i) _).mpr ⟨s,rfl⟩

#print axioms at_limit
abbrev Traces (D : IndDiagram Stage) := colimit (D.F ⋙ executions)
def carry (f : D.value ⟶ E.value) : Traces D → Traces E :=
  IndDiagram.descend executions (IndDiagram.canonical _ D) (IndDiagram.canonical _ E) f

def issuedAt (D : IndDiagram Stage) (i : D.I) (x : Scripts (D.F.obj i)) : Traces D :=
  colimit.ι (D.F ⋙ executions) i x

theorem at_leg {f : D.value ⟶ E.value} {i : D.I} {j : E.I} {a : D.F.obj i ⟶ E.F.obj j}
    (leg : IndDiagram.Represents f i j a) (x : Scripts (D.F.obj i)) :
    carry f (issuedAt D i x) = issuedAt E j (push a x) :=
  ConcreteCategory.congr_hom (IndDiagram.ι_descend executions
    (IndDiagram.canonical _ D) (IndDiagram.canonical _ E) leg) x

theorem equal_iff {i j : D.I} (x : Scripts (D.F.obj i)) (y : Scripts (D.F.obj j)) :
    issuedAt D i x = issuedAt D j y ↔
      ∃ (k : D.I) (u : i ⟶ k) (v : j ⟶ k),
        push (D.F.map u) x = push (D.F.map v) y :=
  Types.FilteredColimit.colimit_eq_iff (D.F ⋙ executions)

/-- The receiving log comes from the chosen representative. After
forgetting the log, this is the inference-theory interpretation. -/
theorem natural (f : D.value ⟶ E.value) (p : Traces D) :
    observed E (carry f p) =
      (InferenceTheory.transport (IndDiagram.mapHom theory f)).map (observed D p) := by
  obtain ⟨i,x,rfl⟩ := Types.jointly_surjective _ (colimit.isColimit (D.F ⋙ executions)) p
  obtain ⟨j,a,h⟩ := IndDiagram.exists_rep f i
  change observed E (carry f (issuedAt D i x)) = _
  erw [at_leg h x]
  exact (observed_at j (push a x)).trans
    ((InferenceTheory.transport_inject (h.map theory) (result x)).symm.trans
      (congrArg (InferenceTheory.transport (IndDiagram.mapHom theory f)).map (observed_at i x).symm))

theorem carry_id (x : Traces D) : carry (𝟙 D.value) x = x :=
  ConcreteCategory.congr_hom (IndDiagram.descend_id executions (IndDiagram.canonical _ D)) x

theorem carry_comp {F : IndDiagram Stage} (f : D.value ⟶ E.value) (g : E.value ⟶ F.value)
    (x : Traces D) : carry (f ≫ g) x = carry g (carry f x) :=
  ConcreteCategory.congr_hom (IndDiagram.descend_comp executions (IndDiagram.canonical _ D)
    (IndDiagram.canonical _ E) (IndDiagram.canonical _ F) f g) x

#print axioms natural
#print axioms equal_iff
#print axioms carry_comp

def submittedLog (X : Stage) (q : Request X.lang.judgments) (log : Record X.lang)
    (h : review X.lang #[] q log) : Scripts X := ⟨(q,log.map visible),log,h,rfl⟩

/-- The categorical action can be obtained by running the translator
of dependent logs at any representative. Each side has its own checked
declarations. The resulting script is independent of the chosen level. -/
theorem runs {f : D.value ⟶ E.value} {i : D.I} {j : E.I} {a : D.F.obj i ⟶ E.F.obj j}
    (leg : IndDiagram.Represents f i j a)
    {q : Request (D.F.obj i).lang.judgments}
    {log : Record (D.F.obj i).lang} (h : review (D.F.obj i).lang #[] q log) :
    ∃ k, ∀ n ≥ k, ∃ out,
      a.val.transport n log = some out ∧
        ∃ ok : review (E.F.obj j).lang #[] (a.val.templates.request q) out,
          carry f (issuedAt D i (submittedLog _ q log h)) =
            issuedAt E j (submittedLog _ (a.val.templates.request q) out ok) := by
  obtain ⟨k,ready⟩ := a.val.reconstruct a.property h
  refine ⟨k,fun n le => ?_⟩
  obtain ⟨out,sent,valid⟩ := ready n le
  refine ⟨out,sent,by simpa [bookMap] using valid,?_⟩
  refine (at_leg leg _).trans (congrArg (issuedAt E j) (Subtype.ext (Prod.ext rfl ?_)))
  exact (a.val.visible_transport sent).symm

#print axioms runs

end

end Direct
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
