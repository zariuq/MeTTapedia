module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PremiseForms
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PathImages
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Equality

/-!
# When two readings give the same installed presentation

The hints used in elaboration are functions. An interpretation must not
compare them on every possible expression. Only their effect on the
written sites matters. We compare the open premises and conclusions
before adaptation to a local reply column. This includes premises below
binders and premises at each member of a collection.

The resulting equality of rule lists preserves the actual occurrence
of each declaration. It makes no identification of equal table rows.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Installation

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)

deriving instance DecidableEq for JudgmentTelescopes.Header
deriving instance DecidableEq for JudgmentTelescopes.Rule
deriving instance DecidableEq for JudgmentTelescopes.Section
deriving instance DecidableEq for MovementTelescopes.Statement
deriving instance DecidableEq for MovementTelescopes.Site
deriving instance DecidableEq for MovementTelescopes.Declarations
deriving instance DecidableEq for MovementTelescopes.Selection

variable {ds : DependentJudgments.Signature}

/-- Compare the advice only in the common formal scope at the declaration.
If that scope cannot even be opened, both lowerings fail. -/
def compares (e : Entry) (ds : DependentJudgments.Signature) (f g : Motion.Suggestions)
    (site : MovementTelescopes.Site) : Bool :=
  match e.atPosition (some site.afterObjects) with
  | none => true
  | some current =>
    match Motion.clause site.statement with
    | none => true
    | some c =>
      match parameters current c.arguments with
      | none => true
      | some p =>
        let s : Motion.Scope p.size := ⟨p.context,p.names,p.sorts⟩
        decide (Motion.PremiseForm.ofPremises current ds f s c.premises =
            Motion.PremiseForm.ofPremises current ds g s c.premises ∧
          Motion.result current ds f s c.outcome = Motion.result current ds g s c.outcome)

theorem lower_eq {e : Entry} {f g : Motion.Suggestions} {site : MovementTelescopes.Site}
    (ok : compares e ds f g site) :
    Motion.lower e ds f site = Motion.lower e ds g site := by
  unfold compares at ok
  cases a : e.atPosition (some site.afterObjects) with
  | none => simp [Motion.lower,a]
  | some current =>
    cases b : Motion.clause site.statement with
    | none => simp [Motion.lower,Motion.openClause,a,b]
    | some c =>
      cases d : parameters current c.arguments with
      | none => simp [Motion.lower,Motion.openClause,a,b,d]
      | some p =>
        simp only [a,b,d,decide_eq_true_eq] at ok
        simp only [Motion.lower,Motion.openClause,a,b,d,bind,Option.bind,
          Motion.PremiseForm.ofPremises_branch,ok.1,ok.2]

theorem compares_self (e : Entry) (ds : DependentJudgments.Signature) (f : Motion.Suggestions)
    (site : MovementTelescopes.Site) : compares e ds f f site := by
  unfold compares
  repeat' first | rfl | split | simp only [decide_eq_true_eq,and_self]

variable (A B : Program)

def same : Bool :=
  decide (A.source = B.source ∧ A.services = B.services) &&
    A.root.source.sites.all fun site =>
      compares A.root.entry A.root.judgments (A.root.advice A.root.entry site)
        (B.root.advice A.root.entry site) site

theorem same_self : same A A := by
  simp [same,List.all_eq_true,compares_self]

def agrees (g : Motion.Advice) :=
  A.root.source.sites.mapM (fun s =>
    Motion.lower A.root.entry A.root.judgments (g A.root.entry s) s) = some A.root.sites

def reread (g : Motion.Advice) (ok : agrees A g) : Program :=
  { A with root := { A.root with advice := g, installed := ok } }

theorem compatible (yes : same A B) : agrees A B.root.advice := by
  obtain ⟨_,each⟩ := Bool.and_eq_true_iff.mp yes
  unfold agrees
  refine Eq.trans ?_ A.root.installed
  generalize A.root.source.sites = xs at each ⊢
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [List.all_cons] at each
    obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp each
    rw [List.mapM_cons,List.mapM_cons,ih rest,(lower_eq step)]

theorem replace (yes : same A B) : B = reread A B.root.advice (compatible A B yes) := by
  have installed := compatible A B yes
  obtain ⟨src,services⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1
  rcases A with ⟨a,⟨s,e,j,rs,f,objs,sig₁,_⟩,atA,us⟩
  rcases B with ⟨b,⟨t,d,l,qs,g,defs,sig₂,made⟩,atB,vs⟩
  dsimp only at src services
  subst b vs
  cases atA
  cases atB
  cases Except.ok.inj (objs.symm.trans defs)
  cases Option.some.inj (sig₁.symm.trans sig₂)
  cases Option.some.inj (installed.symm.trans made)
  rfl

section Rereading

variable (f : Motion.Advice) (ok : agrees A f)

theorem preservesRelated {n : Nat} {s t : Term n} (p : Motion.Display.Related A.root s t) :
    Motion.Display.Related (reread A f ok).root s t := by
  induction p with
  | computation p => exact .computation p
  | same t => exact .same t
  | trans _ _ x y => exact .trans x y
  | symm _ x => exact .symm x
  | app _ _ x y => exact .app x y
  | lam _ x => exact .lam x
  | bag a p => exact .bag a p
  | set a p => exact .set a p
  | collapse source one _ ih => exact .collapse (T := (reread A f ok).root) source one ih

theorem preservesDisplay {fuel : Nat} {q r : Query A.root}
    (given : Motion.Display.agrees A.root fuel q r) :
    ∃ k, Motion.Display.agrees (reread A f ok).root k q r := by
  obtain ⟨g,hs,ps,rfl,facts,fields,related⟩ := Motion.Display.agrees_sound _ given
  exact Motion.Display.agrees_complete _ facts fields
    (fun p mem => preservesRelated A f ok (related p mem))

theorem preservesAdvance {D : Query A.root → Prop} {q : Query A.root}
    (step : Motion.Advance A.root D q) : Motion.Advance (reread A f ok).root D q := by
  have move (d : Motion.Direct A.root D q) : Motion.Direct (reread A f ok).root D q := by
    cases d with
    | source use => exact .source use
    | assumption _ _ _ mem t => exact .assumption _ _ _ mem t
    | structural _ h t => exact .structural _ h t
    | conversion _ _ _ _ _ t e => exact .conversion _ _ _ _ _ t e
  unfold Motion.Advance at step ⊢
  rcases q with ⟨n,Γ,hs,g⟩
  cases g <;> first | exact step | exact move step

theorem child (k : Program.Key) (q : Query A.root) :
    A.child k q = (reread A f ok).child k q := by
  rcases q with ⟨n,Γ,hs,g⟩
  cases k with
  | inl i =>
    simp only [Program.child,reread]
    cases g <;> try rfl
    apply Option.ext
    intro x
    simp only [bind,Option.bind_eq_some_iff,Port.child_equation,Port.child_step]
  | inr i =>
    simp only [Program.child,reread]
    cases g <;> rfl

theorem fields {n : Nat} (x : Term n) :
    collectionFields (reread A f ok).root x = collectionFields A.root x := by
  unfold collectionFields
  split
  · rfl
  · split <;> rfl

theorem member (i : Nat) (q : Query A.root) :
    collectionArgument (reread A f ok).root i q = collectionArgument A.root i q := by
  rcases q with ⟨n,Γ,hs,g⟩
  cases g <;> rfl

theorem atColumn (i : Nat) (q : Query A.root) :
    equationColumn A.root i q = equationColumn (reread A f ok).root i q := by
  rcases q with ⟨n,Γ,hs,g⟩
  cases g <;> try rfl
  rename_i t x y
  simp only [equationColumn]
  dsimp only [reread]
  generalize eq₁ : List.findSome? _ A.root.entry.view = l
  generalize eq₂ : List.findSome? _ A.root.entry.view = r
  have rest : l = r := by
    rw [← eq₁,← eq₂]
    apply congrArg (fun f => List.findSome? f A.root.entry.view)
    funext c
    simp only [bind,pure]
    iterate 8
      congr 1
      funext a
    rcases a with ⟨m,Δ,ks,g⟩
    cases g <;> rfl
  rw [rest]
  cases t <;> try rfl
  cases x <;> try rfl
  cases y <;> rfl

theorem atField (i : Nat) (q : Query A.root) :
    equationContext A.root i q = equationContext (reread A f ok).root i q := by
  rcases q with ⟨n,Γ,hs,g⟩
  cases g <;> try rfl
  simp only [equationContext,member,← atColumn A f ok]
  rfl

theorem row (s : Service) (j : Nat) (q : Query A.root) (ps : List (Query A.root)) :
    s.supports A.root q j ps = s.supports (reread A f ok).root q j ps := by
  rcases s with ⟨name,t⟩
  rcases q with ⟨n,Γ,hs,g⟩
  cases t <;> cases g <;> rfl

/-- Only the fuel of a finite search for a display conversion can change.
All uses retain their own addresses and ordered premises. -/
theorem preservesUse (x : A.Claim) (u : A.Use) (yes : A.grants x u) :
    ∃ v, (reread A f ok).grants x v ∧ (reread A f ok).premises v = A.premises u := by
  rcases u with ⟨k,c,b,r,e⟩ | (law | ⟨i,j,ps⟩) | ⟨n | i,r⟩
  · refine ⟨.inl (k,c,b,r,e),?_,rfl⟩
    change A.permits x (k,c,b,r,e) = true at yes
    change (reread A f ok).permits x (k,c,b,r,e) = true
    unfold Program.permits at yes ⊢
    dsimp only at yes ⊢
    rw [child A f ok] at yes
    exact yes
  · exact ⟨.inr (.inl (.inl law)),((reread A f ok).conversion_iff ..).mpr
      ((A.conversion_iff ..).mp yes),rfl⟩
  · obtain ⟨s,source,support⟩ := (A.provider_iff ..).mp yes
    refine ⟨.inr (.inl (.inr (i,j,ps))),((reread A f ok).provider_iff ..).mpr ⟨s,source,?_⟩,rfl⟩
    exact (row A f ok s j x.val _).symm.trans support
  · obtain ⟨k,test⟩ := preservesDisplay A f ok (Program.display_iff.mp yes)
    exact ⟨.inr (.inr (.inl k,r)),Program.display_iff.mpr test,rfl⟩
  · obtain ⟨_,w,part⟩ := (A.congruence_iff ..).mp yes
    refine ⟨.inr (.inr (.inr i,r)),((reread A f ok).congruence_iff ..).mpr ⟨rfl,w,?_⟩,rfl⟩
    exact (atField A f ok i x.val).symm.trans part

theorem consequence {x : Query A.root} {Γ : A.Claim → Prop} (d : A.consequence Γ x) :
    (reread A f ok).consequence Γ x := by
  intro D facts rules extra
  refine d D facts (fun q typed step => rules q typed (preservesAdvance A f ok step)) ?_
  intro q u granted done
  obtain ⟨v,h,same⟩ := preservesUse A f ok q u granted
  exact extra q v h (by rwa [same])

theorem closed (x : A.Claim) : A.closed x ↔ (reread A f ok).closed x :=
  ⟨consequence A f ok,consequence (reread A f ok) A.root.advice A.root.installed⟩

theorem observations (x y : A.State) :
    (A.sourceGraph.Step x y ↔ (reread A f ok).sourceGraph.Step x y) ∧
    (A.sourceGraph.Equiv x y ↔ (reread A f ok).sourceGraph.Equiv x y) := by
  have eq : A.closed = (reread A f ok).closed := funext fun p => propext (closed A f ok p)
  have view : A.view = (reread A f ok).view := by
    funext p
    rcases p with ⟨⟨n,Γ,hs,g⟩,typed⟩
    cases g <;> rfl
  unfold Program.sourceGraph Program.dynamics
  rw [eq,view]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Rereading

#print axioms consequence
#print axioms observations

#print axioms same_self
#print axioms replace

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Installation
