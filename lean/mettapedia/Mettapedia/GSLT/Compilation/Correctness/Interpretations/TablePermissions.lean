module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.CollectionPermissions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OrdinaryServices

/-!
# Service maps and ordered provider rows

Every source provider is matched to a receiving address. The target
may extend a table but must keep each original tuple at its ordinal
after applying the operator images. Conversion premises are mapped
in their original order. Projections carry their selected endpoints,
and collection membership retains the selected visit.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Service (actualTypes matchesCall)
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)

variable {A B : Program} {a : ActionOf A B} {n : Nat}

namespace ServiceMap

def table (a : ActionOf A B) (s t : Service) : Bool :=
  match s.types,t.types with
  | .table ts rows,.table us values =>
    decide (us = ts.map (expand a.val.symbols) ∧
      values.take rows.length = rows.map (List.map (expand a.val.symbols))) &&
    (List.finRange A.root.judgments.length).all (DirectPorts.atHeader a s.name t.name)
  | _,_ => false

variable {s t : Service} {x : Query A.root} {i : Nat} {ps : List (Query A.root)}

/-- Even identical tuples at two positions have two addresses. -/
theorem ordinal {xs ys : List (List (Term 0))} {row : List (Term 0)}
    (keep : ys.take xs.length = xs.map (List.map (expand a.val.symbols)))
    (hit : xs[i]? = some row) :
    ys[i]? = some (row.map (expand a.val.symbols)) := by
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have same := congrArg (·[i]?) keep
  rw [List.getElem?_map,hit] at same
  simpa [List.getElem?_take,bound] using same

theorem conversions (a : ActionOf A B) (q : Query A.root) (ts row : List (Term 0))
    (xs : List (Term q.depth)) :
    (Service.conversions A.root q ts row xs).map a.val.sequent =
      Service.conversions B.root (a.val.sequent q) (ts.map (expand a.val.symbols))
        (row.map (expand a.val.symbols)) (xs.map (expand a.val.symbols)) := by
  induction ts generalizing row xs with
  | nil => rfl
  | cons t ts ih =>
    cases row with
    | nil => simp [Service.conversions]
    | cons h row =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp only [Service.conversions,List.map_cons,List.zip_cons_cons] at ih ⊢
        exact congrArg₂ List.cons (by simp [OpenAction.sequent,OpenAction.goal]) (ih _ _)

theorem table_image (check : table a s t) (use : s.supports A.root x i ps) :
    t.supports B.root (a.val.sequent x) i (ps.map a.val.sequent) := by
  obtain ⟨nm,kind⟩ := s
  obtain ⟨name,format⟩ := t
  cases kind <;> cases format <;> try contradiction
  rename_i types rows us values
  obtain ⟨n,Γ,hs,g⟩ := x
  cases g <;> try solve | simp [Service.supports,Service.picks] at use
  rename_i c
  obtain ⟨here,ts,row,used,len,rfl⟩ := (Service.supports_table ..).mp use
  simp only [table,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨rfl,keep⟩,headers⟩ := check
  obtain ⟨label,fits,args⟩ := DirectPorts.header (a := a)
    (List.all_eq_true.mp headers _ (List.mem_finRange _)) (beq_iff_eq.mpr here) ts
  change Service.supports _ _ ⟨_,_,_,.judgment (a.val.call c)⟩ _ _ = _
  apply (Service.supports_table ..).mpr
  refine ⟨eq_of_beq label,fits,_,ordinal keep used,by simp [len],?_⟩
  rw [args]
  exact conversions a _ _ _ _

/-- A membership request addresses a particular visit. During an
inclusion the entire term, including all duplicates, stays fixed. -/
def members (a : ActionOf A B) (s t : Service) : Bool :=
  match s.types with
  | .members .. => keepsSymbols a && decide (s.types = t.types) &&
      (List.finRange A.root.judgments.length).all (DirectPorts.atHeader a s.name t.name)
  | _ => false

theorem member_image {h : Hop} (read : action h A B = some a.val)
    (check : members a s t) (use : s.supports A.root x i ps) :
    t.supports B.root (a.val.sequent x) i (ps.map a.val.sequent) := by
  obtain ⟨nm,kind⟩ := s
  obtain ⟨name,format⟩ := t
  cases kind <;> try contradiction
  rename_i kind ty
  simp only [members,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨same,rfl⟩,headers⟩ := check
  have fixed := unchanged read same
  obtain ⟨n,Γ,hs,g⟩ := x
  cases g <;> try solve | simp [Service.supports,Service.picks] at use
  rename_i c
  simp only [Service.supports,Service.picks,Bool.and_eq_true] at use
  obtain ⟨empty,⟨head,types⟩,visit⟩ := use
  obtain ⟨label,fits,args⟩ := DirectPorts.header (a := a)
    (List.all_eq_true.mp headers _ (List.mem_finRange _)) head types
  simp only [fixed,ConstantExpansion.expand_identity,List.map_cons,List.map_nil] at fits
  have sameValues : forward (a.val.call c).values = forward c.values := by
    rw [args,fixed]
    rw [show (expand Tm.const : Term n → Term n) = id from funext ConstantExpansion.expand_identity,
      List.map_id]
  simp only [Service.supports,Service.picks,OpenAction.sequent,OpenAction.goal,List.isEmpty_map,
    label,fits,sameValues,empty,visit,Bool.and_self]

/-- Computed judgments expose two positions of the telescope. Compare
them in the formal context, before any substitution for the caller. -/
def declaredAt (a : ActionOf A B) (src dst : String) (i : Fin A.root.judgments.length) :=
  let entry := A.root.judgments.get i
  if entry.header.name = src then
    let out := a.val.ports i
    let head := (B.root.judgments.get out.index).header
    let atSlot := fun k =>
      (Service.endpoint (ds := A.root.judgments) ⟨i,ids⟩ k).map a.val.endpoint =
        Service.endpoint out k
    decide (head.name = dst ∧ head.observation = entry.header.observation ∧
      head.inputs.length = entry.header.inputs.length ∧ head.outputs.length = entry.header.outputs.length ∧
      atSlot (entry.header.inputs.length - 1) ∧ atSlot entry.header.inputs.length)
  else true

def declared (a : ActionOf A B) (s t : Service) : Bool :=
  decide (s.types = .declared ∧ t.types = .declared) &&
    (List.finRange A.root.judgments.length).all (declaredAt a s.name t.name)

theorem subSlot {ds : DependentJudgments.Signature} {m : Nat} (c : Call ds m)
    (σ : Assignment m n) (k : Nat) :
    Service.endpoint (c.atSub σ) k = (Service.endpoint c k).map (fun p => p.atSub σ) := by
  simp only [Service.endpoint,Call.atSub]
  by_cases h : k < (ds.get c.index).count <;> simp [h,Endpoint.atSub,subst_comp,-List.get_eq_getElem]

theorem slot {c : Call A.root.judgments n} {k : Nat} {e : Endpoint n}
    (formal : (Service.endpoint (ds := A.root.judgments) ⟨c.index,ids⟩ k).map a.val.endpoint =
      Service.endpoint (a.val.ports c.index) k) (get : Service.endpoint c k = some e) :
    Service.endpoint (a.val.call c) k = some (a.val.endpoint e) := by
  let src : Call A.root.judgments (A.root.judgments.get c.index).count := ⟨c.index,ids⟩
  have law : src.atSub c.values = c := by cases c; rfl
  have seen := (subSlot src c.values k).symm.trans ((congrArg (fun q => Service.endpoint q k) law).trans get)
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp seen
  rw [OpenAction.call,subSlot,← formal,hp]
  simp [Endpoint.atSub,OpenAction.endpoint,ConstantExpansion.expand_subst]
  exact ⟨rfl,rfl⟩

theorem declared_image {y : Query A.root} (check : declared a s t)
    (part : s.child A.root x = some y) :
    t.child B.root (a.val.sequent x) = some (a.val.sequent y) := by
  obtain ⟨nm,kind⟩ := s
  obtain ⟨name,format⟩ := t
  simp only [declared,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨rfl,rfl⟩,headers⟩ := check
  obtain ⟨n,Γ,hs,g⟩ := x
  cases g <;> try contradiction
  rename_i c
  simp only [Service.child,guard,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at part
  split at part
  case isFalse => obtain ⟨_,bad,_⟩ := part; cases bad
  rename_i source
  split at part
  case isFalse => obtain ⟨_,_,_,bad,_⟩ := part; cases bad
  rename_i arity
  obtain ⟨_,_,_,_,goal,seen,rfl⟩ := part
  have shape := List.all_eq_true.mp headers c.index (List.mem_finRange _)
  simp only [declaredAt,source,ite_true,decide_eq_true_eq] at shape
  obtain ⟨label,kind,inputs,outputs,first,last⟩ := shape
  have move : Service.observation (a.val.call c) = some (a.val.goal goal) := by
    obtain ⟨l,r,hl,hr,obs⟩ := (Service.observation_iff ..).mp seen
    apply (Service.observation_iff ..).mpr
    change (B.root.judgments.get (a.val.call c).index).header.inputs.length = _ at inputs
    change (B.root.judgments.get (a.val.call c).index).header.observation = _ at kind
    rw [inputs,kind]
    refine ⟨_,_,slot first hl,slot last hr,?_⟩
    rcases obs with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,same,rfl⟩
    · exact .inl ⟨k,rfl⟩
    · exact .inr (.inl ⟨k,rfl⟩)
    · exact .inr (.inr ⟨k,congrArg (expand a.val.symbols) same,rfl⟩)
  have ar : (!(B.root.judgments.get (a.val.call c).index).header.inputs.isEmpty ∧
      (B.root.judgments.get (a.val.call c).index).header.outputs.length = 1) := by
    change (B.root.judgments.get (a.val.call c).index).header.inputs.length = _ at inputs
    change (B.root.judgments.get (a.val.call c).index).header.outputs.length = _ at outputs
    simp only [Bool.not_eq_true',List.isEmpty_eq_false_iff,← List.length_pos_iff] at arity ⊢
    rw [inputs,outputs]
    exact arity
  change (B.root.judgments.get (a.val.call c).index).header.name = _ at label
  simp only [Service.child,OpenAction.sequent,OpenAction.goal,label,guard,ite_true,ar,true_and,
    bind,pure,Option.bind_some,move]

/-- Every service has an address and proof obligations specific to
the kind of observation it provides. -/
def matchesService (a : ActionOf A B) (s t : Service) :=
  DirectPorts.same a s t || table a s t || members a s t || declared a s t

theorem use_row {h : Hop} (read : action h A B = some a.val)
    (ok : matchesService a s t) (use : s.supports A.root x i ps) :
    t.supports B.root (a.val.sequent x) i (ps.map a.val.sequent) := by
  simp only [matchesService,Bool.or_eq_true] at ok
  rcases ok with ((proj | rows) | mem) | fixed
  · cases kind : s.types <;> simp [DirectPorts.same,kind] at proj
    simp [Service.supports,Service.picks,kind] at use
  · exact table_image rows use
  · exact member_image read mem use
  · have kind := (of_decide_eq_true (Bool.and_eq_true_iff.mp fixed).1).1
    simp [Service.supports,Service.picks,kind] at use

theorem use_child {y : Query A.root} (ok : matchesService a s t)
    (part : s.child A.root x = some y) :
    t.child B.root (a.val.sequent x) = some (a.val.sequent y) := by
  simp only [matchesService,Bool.or_eq_true] at ok
  rcases ok with ((proj | rows) | mem) | fixed
  · exact DirectPorts.child proj part
  · cases kind : s.types <;> try solve | simp [table,kind] at rows
    cases x with | mk _ _ _ g => cases g <;> simp [Service.child,kind] at part
  · cases kind : s.types <;> try solve | simp [members,kind] at mem
    cases x with | mk _ _ _ g => cases g <;> simp [Service.child,kind] at part
  · exact declared_image fixed part

def covered (a : ActionOf A B) := A.services.all fun s => B.services.any (matchesService a s)

theorem atIndex (ok : covered a) (here : A.services[i]? = some s) :
    ∃ (j : Nat) (t : Service), B.services[j]? = some t ∧ matchesService a s t := by
  obtain ⟨u,mem,matchDst⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp ok s (List.mem_of_getElem? here))
  obtain ⟨j,hj,placed⟩ := List.mem_iff_getElem.mp mem
  exact ⟨j,u,(List.getElem?_eq_getElem hj).trans (congrArg some placed),matchDst⟩

#print axioms table_image
#print axioms member_image
#print axioms declared_image

/-- Strict transport requires a compatible position and does not
replace that position by a sequence of intermediate applications. -/
def fitsPositions (a : ActionOf A B) : Bool :=
  (List.range A.source.sites.length).all fun i =>
    (atPosition A i).all fun u =>
      (List.range B.source.sites.length).any fun j =>
        (atPosition B j).any fun v => Column.fits a u v

theorem member {x y : Query A.root} (ok : fitsPositions a)
    (part : A.child (.inl i) x = some y) :
    ∃ j, B.child (.inl j) (a.val.sequent x) = some (a.val.sequent y) := by
  obtain ⟨bound,on⟩ := Column.active part
  obtain ⟨u,first⟩ := Option.isSome_iff_exists.mp on
  have found := List.all_eq_true.mp ok i (List.mem_range.mpr bound)
  rw [first,Option.all_some] at found
  obtain ⟨j,_,last⟩ := List.any_eq_true.mp found
  obtain ⟨v,second,good⟩ := (Option.any_eq_true ..).mp last
  obtain ⟨f⟩ := Column.fits_iff.mp good
  exact ⟨j,Column.child first second f part⟩

end ServiceMap

/-- An operator need not be sent to a single name. Its image has
to support the selected columns, and the argument templates of each
judgment have to preserve displays. -/
def strictPermissions (a : ActionOf A B) : Bool :=
  portContexts a && keepsLaws a && (fieldImages a || CollectionPermissions.checked a) &&
    ServiceMap.covered a && ServiceMap.fitsPositions a

theorem ServiceMap.rows {h : Hop} (read : action h A B = some a.val) (providers : ServiceMap.covered a) :
    ∀ x i j ps, A.grants x (.inr (.inl (.inr (i,j,ps)))) →
      ∃ l m qs, B.grants (a.claim x) (.inr (.inl (.inr (l,m,qs)))) ∧
        ∀ z ∈ qs, ∃ y ∈ ps, z = a.claim y := by
  intro x i j ps used
  obtain ⟨s,here,available⟩ := (A.provider_iff .modulo ..).mp used
  obtain ⟨k,t,found,same⟩ := ServiceMap.atIndex providers here
  refine ⟨k,j,ps.map a.claim,(B.provider_iff ..).mpr ⟨t,found,?_⟩,?_⟩
  · have translated := ServiceMap.use_row read same available
    simpa only [ActionOf.claim,List.map_map,Function.comp_def] using translated
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact ⟨w,hw,rfl⟩

theorem strict_services {h : Hop} (read : action h A B = some a.val)
    (yes : strictPermissions a) : StrictServices a := by
  simp only [strictPermissions,Bool.and_eq_true,Bool.or_eq_true] at yes
  obtain ⟨⟨⟨⟨ports,laws⟩,fields⟩,providers⟩,places⟩ := yes
  have display := display_action read ports
  refine ⟨⟨ServiceMap.rows read providers,display.shows laws,?_⟩,?_⟩
  · rcases fields with simple | shown
    · exact at_field simple
    · exact CollectionPermissions.atField display.fixed shown
  · intro k x y inside
    cases k with
    | inl i =>
      obtain ⟨j,h⟩ := ServiceMap.member places inside
      exact ⟨.inl j,h⟩
    | inr i =>
      obtain ⟨s,here,allowed⟩ := Option.bind_eq_some_iff.mp inside
      obtain ⟨k,t,found,matchDst⟩ := ServiceMap.atIndex providers here
      exact ⟨.inr k,Option.bind_eq_some_iff.mpr ⟨t,found,ServiceMap.use_child matchDst allowed⟩⟩

#print axioms strict_services

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
