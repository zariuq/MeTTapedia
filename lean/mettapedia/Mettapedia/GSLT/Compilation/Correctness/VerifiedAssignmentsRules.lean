module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedCompilation

/-!
# Typed calls with the requested formation records

Thread the constraints on the selected sites through the ordinary
typed trace constructors. Recover the exact receipt list from the
witness order, including repeated uses of a declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignments

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef WellSorted
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (Assignment)
open AuthoredCompilation (Declaration)

open Engine (RelationEnv)
open TypedOccurrences (Formation Demand Port Ports Assigned Fillers)
open TypedFirings (visits childVisits portVisits)
open AuthoredStages.RuleObservations (positions ordered)

variable {D : Declaration}

abbrev Offers (d : Declaration) := Nat → ModuleReplay.Offer d.installation.receiver

variable (O : Offers D) (F : FreeTypeContext)

def Allowed (xs : List D.installation.receiver.Selection) : Prop :=
  ∀ j ∈ xs, ModuleReplay.record D.installation.receiver j = O j.position.val

def Ready (E : RelationEnv) (Γ : List TypeExpr) (a b : TypeExpr)
    (x : Pattern) (w : Witness) (y : Pattern) : Prop :=
  ∃ tr : TypedOccurrences.Trace E D.language D.installation.receiver.sites F Γ a b x w y, Allowed O (visits tr)

def CheckedPort (E : RelationEnv) (Γ : List TypeExpr) (f : Frame) (bs : Bindings)
    (p : Premise) (d : Demand) (w : Witness) (z : Bindings) : Prop :=
  ∃ tr : Port E D.language D.installation.receiver.sites F Γ [] f bs p d w z,
    Allowed O (childVisits tr)

def CheckedPorts (E : RelationEnv) (Γ : List TypeExpr) (f : Frame)
    (ctx : TypedOccurrences.Context) (bs : Bindings)
    (ps : List Premise) (ds : List Demand) (ws : List Witness) (z : Bindings) : Prop :=
  ∃ tr : Ports E D.language D.installation.receiver.sites F Γ f ctx bs ps ds ws z,
    Allowed O (portVisits tr)

variable {O F}

variable {E : RelationEnv} {Γ : List TypeExpr} {i : Nat} {form : Formation}
    {r : RewriteRule} {f : Frame} {bs mid final : Bindings} {x y : Pattern} {w : Witness}
    {p : Premise} {d : Demand} {ps : List Premise} {ds : List Demand} {ws : List Witness}
    {ctx : TypedOccurrences.Context}

def proposed (o : Offers D) (i : Nat) : Option Formation :=
  (ModuleReplay.accept _ (o i)).map (fun x => x.result.formation)

theorem obtain_site (pos : (O i).position = i) (lookup : proposed O i = some form)
    (decl : D.language.rewrites[i]? = some r) :
    ∃ k : D.installation.receiver.Selection, (D.installation.receiver.sites.index k).val = i ∧
      D.installation.receiver.sites.formation k = form ∧ D.installation.receiver.sites.rule k = r ∧
      ModuleReplay.record D.installation.receiver k = O k.position.val := by
  obtain ⟨k,offered,formed⟩ := Option.map_eq_some_iff.mp lookup
  have receipt := (ModuleReplay.accept_iff _ _ _).mp offered
  have index : k.position.val = i := (congrArg ModuleReplay.Offer.position receipt).trans pos
  refine ⟨k,index,formed,?_,by rw [index];exact receipt⟩
  rw [← index,List.getElem?_eq_getElem k.position.isLt] at decl
  exact Option.some.inj decl

theorem fire (pos : (O i).position = i) (lookup : proposed O i = some form)
    (decl : D.language.rewrites[i]? = some r)
    (source : HasType D.language F Γ x form.input)
    (matched : bs ∈ Inputs.schematic.matchLeft r x)
    (initially : Assigned D.language F Γ form.locals bs)
    (children : CheckedPorts O F E Γ (Inputs.schematic.start r) form.locals bs r.premises form.premises ws final)
    (made : ruleReduct? r final .schematic = some y)
    (target : HasType D.language F Γ y form.output) :
    Ready O F E Γ form.input form.output x (.rule i bs ws) y := by
  obtain ⟨k,rfl,rfl,rfl,recorded⟩ := obtain_site pos lookup decl
  obtain ⟨tr,h⟩ := children
  refine ⟨.rule (env := E) (l := D.language) (sites := D.installation.receiver.sites)
    (judge := HasType D.language F) k source matched initially tr made target,?_⟩
  change Allowed O (k :: portVisits tr)
  intro j hit
  rcases List.mem_cons.mp hit with rfl | m
  · exact recorded
  · exact h j m

theorem CheckedPorts.stop (full : Fillers (HasType D.language F) Γ bs ctx) :
    CheckedPorts O F E Γ f ctx bs [] [] [] bs :=
  ⟨.nil full,by rw [portVisits];exact fun _ h => nomatch h⟩

theorem CheckedPorts.more (head : CheckedPort O F E Γ f bs p d w mid)
    (ok : Assigned D.language F Γ ctx mid)
    (tail : CheckedPorts O F E Γ (Inputs.schematic.next f) ctx mid ps ds ws final) :
    CheckedPorts O F E Γ f ctx bs (p::ps) (d::ds) (w::ws) final := by
  obtain ⟨a,yes⟩ := head
  obtain ⟨b,rest⟩ := tail
  refine ⟨.cons mid a ok b,?_⟩
  rw [portVisits]
  intro j hit
  exact (List.mem_append.mp hit).elim (yes j) (rest j)

theorem CheckedPort.invoke {s t : Pattern} {a b : TypeExpr} {ms : Bindings} {Δ : List TypeExpr}
    (ends : stepEndpoints p = some (s,t))
    (kind : TypedOccurrences.CallForm [] p Δ a b)
    (depth : Δ.length = Inputs.schematic.level f p)
    (sent : Inputs.schematic.request? f bs (Inputs.schematic.level f p) s final = some x)
    (child : Ready O F E (Δ ++ Γ) a b x w y)
    (received : ms ∈ Inputs.schematic.outputs f (Inputs.schematic.level f p) t y
      (Inputs.schematic.enter? bs s final))
    (merged : Inputs.schematic.resolve? bs s ms final = some final) :
    CheckedPort O F E Γ f bs p (.call Δ a b) (.premiseStep w y ms final) final := by
  obtain ⟨tr,h⟩ := child
  refine ⟨.call ends kind depth sent tr received merged,?_⟩
  rw [childVisits]
  exact h

theorem CheckedPort.query {name : String} {args values : List Pattern} {types : List TypeExpr}
    (seen : final ∈ Guard.observe (some f) E D.language bs (.relationQuery name args))
    (offer : f.offer final 0 args = some values)
    (typed : List.Forall₂ (HasType D.language F Γ) values types) :
    CheckedPort O F E Γ f bs (.relationQuery name args) (.relation types) (.base final) final :=
  ⟨.relation seen ⟨values,offer,typed⟩,by rw [childVisits];exact fun _ h => nomatch h⟩

theorem CheckedPort.fresh {test : FreshnessCondition}
    (seen : final ∈ Guard.observe (some f) E D.language bs (.freshness test)) :
    CheckedPort O F E Γ f bs (.freshness test) .fresh (.base final) final :=
  ⟨.fresh seen,by rw [childVisits];exact fun _ h => nomatch h⟩

theorem Ready.observed {a b : TypeExpr}
    (keep : ModuleReplay.retains D.source D.installation.receiver
      ((List.range D.language.rewrites.length).map O))
    (h : Ready O F E Γ a b x w y) :
    AuthoredFormation.Observed E F Γ a b x w y D.installation ((positions w).map O) := by
  obtain ⟨tr,ok⟩ := h
  have same : (visits tr).map (ModuleReplay.record D.installation.receiver) =
      (positions w).map O := by
    rw [← ordered tr,List.map_map]
    exact List.map_congr_left ok
  refine ⟨tr,(ModuleReplay.retains_iff D.installation.receiver D.source _).mp ?_,same⟩
  unfold ModuleReplay.retains at keep ⊢
  apply List.all_eq_true.mpr
  intro o member
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp member
  exact List.all_eq_true.mp keep _ (List.mem_map.mpr
    ⟨j.position.val,List.mem_range.mpr j.position.isLt,(ok j mem).symm⟩)

#print axioms fire
#print axioms Ready.observed

end Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignments
