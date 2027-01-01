module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedCompilation

/-!
# Simultaneous choices of all declarations

A successful submission at a fixed signature uses finitely many sorts,
collection views and rule positions. Each position has its own search
depth. Their maximum works for the complete installation, including
the equations in both orientations.

The choices are stored independently at each position. Listing all
combinations is an optional reading of this product. A compiler can
check a proposed tuple without realizing the product first. For general
enumeration the local binding and sort checks run before this product.
The list of accepted installations, including repetition and order,
agrees with enumerating the entire product at each level.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open ModuleGrammar (Entry)
open TypedOccurrenceReader (Reading)

variable {l : LanguageDef.Source} (e : Entry) (R : Reading l) (source : Spelling e)

def ruleOptions (n i : Nat) : List (ModuleReplay.Offer R) :=
  if ix : i < l.rewrites.length then
    (FormationChoices.within R e source.val ⟨i,ix⟩ n).map (ModuleReplay.record R)
  else []

def lawOptions (n i : Nat) : List (LawOffer R) :=
  if ix : i < l.equations.length then
    match e.language.equations[i]?,source.val.equations[i]? with
    | some original,some written =>
      let q := l.equations.get ⟨i,ix⟩
      match EquationFormation.menu R q n with
      | .error _ => []
      | .ok proposals =>
        proposals.flatMap fun a =>
          match EquationFormation.prepare R ⟨written,original⟩ q a with
          | .error _ => []
          | .ok schema =>
            match SortInference.constraints R.source.signature schema with
            | .error _ => []
            | .ok problem =>
              (SortEnumeration.choices problem (SortEnumeration.sorts R.source.families [] n)).map
                (LawOffer.mk i a)
    | _,_ => []
  else []

theorem recognised_rule {data : ModuleReplay.Offer R} {site : RuleSite e R}
    (seen : recogniseRule e R source data = .ok site) :
    ∃ n, ∀ k ≥ n, data ∈ ruleOptions e R source k site.selection.position.val := by
  unfold recogniseRule at seen
  split at seen
  · rename_i choice selected
    have same := (ModuleReplay.accept_iff R data choice).mp selected
    obtain ⟨i,typed⟩ := FormationChoices.eventually R choice
    unfold rule at seen
    split at seen
    · contradiction
    · split at seen
      · split at seen
        · rename_i kept
          split at seen
          · contradiction
          · cases seen
            refine ⟨i,fun k le => ?_⟩
            simp only [ruleOptions,choice.position.isLt,dite_eq_left,Fin.eta]
            exact List.mem_map.mpr ⟨choice,List.mem_filter.mpr ⟨typed k le,kept⟩,same⟩
        · contradiction
      · contradiction
  · contradiction

private theorem next {α β : Type} {x : Decode α} {f : α → Decode β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error msg => contradiction
  | ok a => exact ⟨a,rfl,h⟩

theorem recognised_law {data : LawOffer R} {site : LawSite e R}
    (seen : recogniseLaw e R source data = .ok site) :
    ∃ n, ∀ k ≥ n, data ∈ lawOptions e R source k site.position.val := by
  unfold recogniseLaw at seen
  split at seen
  · rename_i ix
    dsimp only at seen
    split at seen
    · rename_i original written raw labelled
      obtain ⟨selected,ok,read⟩ := next seen
      have position : site.position.val = data.position := by
        unfold law at read
        split at read
        · split at read
          · contradiction
          · cases read
            rfl
        · contradiction
      obtain ⟨d,available⟩ := EquationFormation.offered R ok
      obtain ⟨_,s,p,_,prep,constraints,solution⟩ := EquationFormation.solved R ok
      obtain ⟨b,types⟩ := SortEnumeration.choices_eventually R.source.families [] solution
      refine ⟨max d b,fun k le => ?_⟩
      obtain ⟨candidates,menu,mem⟩ := available k (le_trans (le_max_left ..) le)
      rw [position]
      simp only [lawOptions,ix,dite_eq_left,raw,labelled,menu]
      refine List.mem_flatMap.mpr ⟨_,mem,?_⟩
      simp only [prep,constraints]
      exact List.mem_map.mpr ⟨data.arguments,types k (le_trans (le_max_right ..) le),rfl⟩
    · contradiction
  · contradiction

/-- Independently chosen witnesses at a finite list of positions are
eventually available together. Neither the order nor repeated positions
are changed by taking this common level. -/
private theorem sections {α β : Type} (options : Nat → Nat → List α) (position : β → Nat)
    (test : α → Decode β) (available : ∀ {a b}, test a = .ok b →
      ∃ n, ∀ k ≥ n, a ∈ options k (position b))
    {as : List α} {bs : List β} (seen : as.mapM test = .ok bs) :
    ∃ n, ∀ k ≥ n, as ∈ ((bs.map position).map (options k)).sections := by
  induction as generalizing bs with
  | nil =>
    cases seen
    exact ⟨0,fun _ _ => List.mem_sections.mpr .nil⟩
  | cons a xs ih =>
    rw [List.mapM_cons] at seen
    obtain ⟨b,hb,rest⟩ := next seen
    obtain ⟨ys,hy,eq⟩ := next rest
    cases eq
    obtain ⟨i,first⟩ := available hb
    obtain ⟨j,later⟩ := ih hy
    refine ⟨max i j,fun k le => List.mem_sections.mpr ?_⟩
    exact .cons (first k (le_trans (le_max_left ..) le))
      (List.mem_sections.mp (later k (le_trans (le_max_right ..) le)))

/-- The factorized form does not copy unrelated declarations when
testing another choice at one site. -/
structure Alternatives (R : Reading l) where
  rules : List (List (ModuleReplay.Offer R))
  laws : List (List (LawOffer R))

section
variable {R}

def Alternatives.contains (d : Alternatives R) (o : Offers R) : Prop :=
  List.Forall₂ (· ∈ ·) o.rules d.rules ∧ List.Forall₂ (· ∈ ·) o.laws d.laws

def Alternatives.enumerate (d : Alternatives R) : List (Offers R) :=
  d.rules.sections.flatMap fun rs => d.laws.sections.map (Offers.mk rs)

theorem Alternatives.mem_iff (d : Alternatives R) (o : Offers R) :
    o ∈ d.enumerate ↔ d.contains o := by
  obtain ⟨rs,qs⟩ := o
  simp [enumerate,contains,List.mem_sections]

end

def alternatives (h : Nat) : Alternatives R :=
  let names := spelling e
  Alternatives.mk
    ((List.range e.language.rewrites.length).map (ruleOptions e R names h))
    ((List.range e.language.equations.length).map (lawOptions e R names h))

theorem simultaneously {data : Offers R} {p : Plan e R}
    (ordered : assemble e R data = .ok p) :
    ∃ n, ∀ k ≥ n, (alternatives e R k).contains data := by
  unfold assemble at ordered
  dsimp only at ordered
  obtain ⟨rs,parsedRules,tail⟩ := next ordered
  obtain ⟨qs,parsedLaws,checked⟩ := next tail
  obtain ⟨i,rules⟩ := sections (ruleOptions e R (spelling e)) (fun s => s.selection.position.val)
    (recogniseRule e R (spelling e)) (recognised_rule e R (spelling e)) parsedRules
  obtain ⟨j,laws⟩ := sections (lawOptions e R (spelling e)) (fun s => s.position.val)
    (recogniseLaw e R (spelling e)) (recognised_law e R (spelling e)) parsedLaws
  unfold plan at checked
  split at checked
  · rename_i rs_eq
    split at checked
    · rename_i qs_eq
      rw [rs_eq] at rules
      rw [qs_eq] at laws
      refine ⟨max i j,fun k le => ?_⟩
      exact ⟨List.mem_sections.mp (rules k (le_trans (le_max_left ..) le)),
        List.mem_sections.mp (laws k (le_trans (le_max_right ..) le))⟩
    · contradiction
  · contradiction

/-! ## When the source positions suffice to construct an installation -/

open Mettapedia.OSLF.MeTTaIL Syntax
open ParametricDecode (heads Family)

namespace Plan

variable {e : Entry} {R : Reading l}

private def accepts {α : Type} (x : Decode α) := ∃ y, x = .ok y

private theorem each {α β : Type} (xs : List α) (f : α → Decode β) :
    accepts (xs.mapM f) ↔ ∀ x ∈ xs, accepts (f x) := by
  induction xs with
  | nil => exact ⟨(fun _ _ h => nomatch h), fun _ => ⟨[],rfl⟩⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons,← ih,List.mapM_cons]
    cases f x <;> cases xs.mapM f <;> simp [accepts,bind,Except.bind,pure,Except.pure]

def sortsOf (l : LanguageDef.Source) := heads (l.types.map (fun d => Family.mk d []))

private def Header (l : LanguageDef.Source) (rs : List LogicRelationDecl) :=
  let fs := l.types.map (fun d => Family.mk d [])
  (ParametricImports.labels fs).Nodup ∧
  (∃ cs, l.terms.mapM (CollectionViews.signatureOf (heads fs)) = .ok cs ∧
    (cs.map (·.body.label)).Nodup) ∧
  ∃ js, rs.mapM (TypedOccurrenceReader.relation (heads fs)) = .ok js ∧
    (js.map (·.body.form.label)).Nodup

private def Bodies (l : LanguageDef.Source) :=
  (∀ a ∈ l.equations, accepts (CollectionViews.equationScheme (sortsOf l) a)) ∧
  ∀ r ∈ l.rewrites, accepts (ParametricImports.ordinaryRule (sortsOf l) r)

private theorem thrown {α : Type} (msg : String) : (throw msg : Decode α) = .error msg := rfl

private theorem signature_iff (rs : List LogicRelationDecl) :
    accepts (TypedOccurrenceReader.signature l rs) ↔ Header l rs ∧ Bodies l := by
  let fs := l.types.map (fun d => Family.mk d [])
  unfold Bodies
  rw [← each,← each]
  unfold Header sortsOf TypedOccurrenceReader.signature CollectionViews.vocabulary
  by_cases distinct : (ParametricImports.labels fs).Nodup
  · dsimp only [fs] at distinct
    simp only [distinct,↓reduceIte,bind,Except.bind,true_and]
    cases l.terms.mapM (CollectionViews.signatureOf (heads fs)) with
    | error => simp [accepts]
    | ok cs =>
      cases l.equations.mapM (CollectionViews.equationScheme (heads fs)) with
      | error => simp [accepts]
      | ok es =>
        cases l.rewrites.mapM (fun r => ParametricImports.ordinaryRule (heads fs) r) with
        | error => simp [accepts]
        | ok ds =>
          dsimp only [fs] at cs es ds
          by_cases labels : (cs.map (·.body.label)).Nodup
          · simp [ParametricImports.checkNames,accepts,bind,Except.bind,pure,Except.pure,labels]
            cases rs.mapM (TypedOccurrenceReader.relation (heads fs)) with
            | error => simp
            | ok js =>
              dsimp only [fs] at js
              by_cases good : (js.map (·.body.form.label)).Nodup <;> simp [good,thrown]
          · simp [ParametricImports.checkNames,labels,accepts,bind,Except.bind,thrown]
  · dsimp only [fs] at distinct
    simp [distinct,accepts,bind,Except.bind,thrown]

theorem rule_recovers (s : RuleSite e R) :
    recogniseRule e R (spelling e) (ModuleReplay.record R s.selection) = .ok s := by
  obtain ⟨sel,r,found,typed,kept,args,ok⟩ := s
  have allowed : e.permitsAt l (spelling e).val sel.position.val sel.annotations.collections = true := (e.retainsAt_iff l ..).mpr kept
  simp only [recogniseRule,(ModuleReplay.accept_iff R _ sel).mpr rfl]
  unfold rule
  split <;> rename_i eq
  · rw [found] at eq
    contradiction
  · cases Option.some.inj (eq.symm.trans found)
    simp only [dite_eq_left typed,dite_eq_left allowed]
    split <;> rename_i same
    · rw [ok] at same
      contradiction
    · cases Except.ok.inj (same.symm.trans ok)
      rfl

/-- A law must recover both directions from the same written
annotations and arguments. A direction chosen in isolation is insufficient. -/
def Coherent (s : LawSite e R) :=
  ∃ a ts, EquationFormation.atSorts R ⟨s.written,s.original⟩ (l.equations.get s.position) a ts =
    .ok s.formation

theorem law_recovers (s : LawSite e R) :
    (∃ o, recogniseLaw e R (spelling e) o = .ok s) ↔ Coherent s := by
  constructor
  · rintro ⟨o,seen⟩
    unfold recogniseLaw at seen
    split at seen
    · dsimp only at seen
      split at seen
      · rename_i r w raw label
        obtain ⟨a,ok,h⟩ := next seen
        unfold law at h
        split at h
        · split at h
          · contradiction
          · cases h
            exact ⟨_,_,ok⟩
        · contradiction
      · contradiction
    · contradiction
  · rintro ⟨a,ts,h⟩
    obtain ⟨i,r,w,h₁,h₂,form,typed,args,checked⟩ := s
    refine ⟨⟨i.val,a,ts⟩,?_⟩
    simp only [recogniseLaw,dite_eq_left i.isLt,Fin.eta,spelling]
    split
    · rename_i raw label
      cases Option.some.inj (raw.symm.trans h₁)
      cases Option.some.inj (label.symm.trans h₂)
      simp only [h,bind,Except.bind,law,dite_eq_left typed]
      split <;> rename_i same
      · rw [checked] at same; contradiction
      · cases Except.ok.inj (same.symm.trans checked)
        rfl
    · rename_i miss; exact (miss _ _ h₁ h₂).elim

private theorem choices_for {α β : Type} (f : α → Decode β) (ys : List β) :
    (∃ xs : List α, xs.mapM f = .ok ys) ↔ ∀ y ∈ ys, ∃ x, f x = .ok y := by
  constructor
  · rintro ⟨xs,seen⟩
    induction xs generalizing ys with
    | nil =>
      cases seen
      exact fun _ h => nomatch h
    | cons x xs ih =>
      rw [List.mapM_cons] at seen
      obtain ⟨y,first,tail⟩ := next seen
      obtain ⟨zs,rest,done⟩ := next tail
      cases done
      exact List.forall_mem_cons.mpr ⟨⟨x,first⟩,ih _ rest⟩
  · induction ys with
    | nil => exact fun _ => ⟨[],rfl⟩
    | cons y ys ih =>
      intro all
      obtain ⟨x,first⟩ := all y List.mem_cons_self
      obtain ⟨xs,more⟩ := ih (List.forall_mem_cons.mp all).2
      exact ⟨x :: xs,by simp [List.mapM_cons,first,more,bind,Except.bind,pure,Except.pure]⟩

theorem assemble_iff (p : Plan e R) :
    (∃ o, assemble e R o = .ok p) ↔ ∀ s ∈ p.laws, Coherent s := by
  constructor
  · rintro ⟨o,seen⟩
    unfold assemble at seen
    obtain ⟨rs,_,next_⟩ := next seen
    obtain ⟨ls,done,eq⟩ := next next_
    unfold plan at eq
    split at eq
    · split at eq
      · cases eq
        exact fun s mem => (law_recovers s).mp ((choices_for _ _).mp ⟨_,done⟩ s mem)
      · contradiction
    · contradiction
  · intro coherent
    obtain ⟨rs,first⟩ := (choices_for (recogniseRule e R (spelling e)) p.rules).mpr
      (fun r _ => ⟨_,rule_recovers r⟩)
    obtain ⟨ls,last⟩ := (choices_for (recogniseLaw e R (spelling e)) p.laws).mpr
      (fun q mem => (law_recovers q).mpr (coherent q mem))
    refine ⟨⟨rs,ls⟩,?_⟩
    simp only [assemble,first,last,bind,Except.bind,plan,dite_eq_left p.orderedRules,
      dite_eq_left p.orderedLaws]

/-- Every equation must come from one sort assignment read in both
directions. The binding arguments and the projection of local freshness
are visible before the final sort and scope checks at each position. -/
def Formed (p : Plan e R) : Prop :=
  (∀ a ∈ p.laws, Coherent a) ∧
  (∀ a ∈ p.laws, ∃ q, CollectionViews.equationScheme (sortsOf e.language) a.emitted = .ok q) ∧
  ∀ r ∈ p.rules, ∃ q, ParametricImports.ordinaryRule (sortsOf e.language) r.emitted = .ok q

private theorem header (fromEntry : Input e l) (p : Plan e R) :
    Header p.language R.relations := by
  have known := ((signature_iff (l := l) R.relations).mp ⟨_,R.accepted⟩).1
  unfold Header at known
  rw [fromEntry.body.types,fromEntry.body.constructors] at known
  exact known

theorem formed_iff (fromEntry : Input e l) (p : Plan e R) :
    p.Formed ↔ (∃ o, assemble e R o = .ok p) ∧ ∃ rx, p.read = .ok rx := by
  rw [assemble_iff]
  apply and_congr_right
  intro _
  have ok : (∃ rx, p.read = .ok rx) ↔
      accepts (TypedOccurrenceReader.signature p.language R.relations) := by
    unfold read TypedOccurrenceReader.read TypedOccurrenceReader.readAt accepts
    split <;> rename_i eq <;> simp [eq]
  rw [ok,signature_iff,and_iff_right (header fromEntry p)]
  unfold Bodies
  simp only [language,List.forall_mem_map,accepts]
  rfl

/-- Local formation at a written position. All positions share the
same underlying signature. They can choose different sort instances. -/
def Covers (e : Entry) (R : Reading l) :=
  (∀ i, i < e.language.rewrites.length →
    ∃ r : RuleSite e R, r.selection.position.val = i ∧
      ∃ q, ParametricImports.ordinaryRule (sortsOf e.language) r.emitted = .ok q) ∧
  ∀ i, i < e.language.equations.length →
    ∃ a : LawSite e R, a.position.val = i ∧ Coherent a ∧
      ∃ q, CollectionViews.equationScheme (sortsOf e.language) a.emitted = .ok q

private theorem ordered {α : Type} (atPos : α → ℕ) (P : α → Prop) (n : ℕ) :
    (∀ i, i < n → ∃ x, atPos x = i ∧ P x) ↔
      ∃ xs : List α, xs.map atPos = List.range n ∧ ∀ x ∈ xs, P x := by
  constructor
  · intro each
    have gather (is : List ℕ) (bounded : ∀ i ∈ is, i < n) :
        ∃ xs : List α, xs.map atPos = is ∧ ∀ x ∈ xs, P x := by
      induction is with
      | nil => exact ⟨[],rfl,by simp⟩
      | cons i is ih =>
        obtain ⟨x,idx,good⟩ := each i (List.forall_mem_cons.mp bounded).1
        obtain ⟨xs,rest,later⟩ := ih (List.forall_mem_cons.mp bounded).2
        exact ⟨x :: xs,by rw [List.map_cons,idx,rest],List.forall_mem_cons.mpr ⟨good,later⟩⟩
    exact gather _ (fun _ m => List.mem_range.mp m)
  · rintro ⟨xs,order,all⟩ i hi
    have found : i ∈ xs.map atPos := by rw [order]; exact List.mem_range.mpr hi
    obtain ⟨x,mem,here⟩ := List.mem_map.mp found
    exact ⟨x,here,all x mem⟩

theorem covers_iff : Covers e R ↔ ∃ p : Plan e R, p.Formed := by
  unfold Covers
  rw [ordered (α := RuleSite e R) (·.selection.position.val),
    ordered (α := LawSite e R) (·.position.val)]
  constructor
  · rintro ⟨⟨rs,i,rules⟩,qs,j,laws⟩
    exact ⟨⟨rs,qs,i,j⟩,fun a h => (laws a h).1,fun a h => (laws a h).2,rules⟩
  · rintro ⟨p,h,q,r⟩
    exact ⟨⟨_,p.orderedRules,r⟩,_,p.orderedLaws,fun a m => ⟨h a m,q a m⟩⟩

theorem submitted (s : Submission e) {c : Installation e} (h : s.issue = .ok c) :
    Covers e s.proposals := by
  obtain ⟨p,seen,installed⟩ :=
    next (x := assemble e s.proposals s.choices) (f := install s.origin) h
  apply covers_iff.mpr
  refine ⟨p,(formed_iff s.origin p).mpr ⟨⟨_,seen⟩,?_⟩⟩
  unfold install at installed
  split at installed
  · contradiction
  · exact ⟨_,by assumption⟩

theorem offered (s : Signature e) (h : Covers e s.proposals) :
    ∃ (x : Submission e) (c : Installation e), x.signature = s ∧ x.issue = .ok c := by
  obtain ⟨p,formed⟩ := covers_iff.mp h
  obtain ⟨⟨o,seen⟩,r,ok⟩ := (formed_iff s.origin p).mp formed
  refine ⟨⟨s.input,s.origin,s.proposals,o⟩,⟨_,s.origin,s.proposals,p,r,ok⟩,rfl,?_⟩
  simp only [Submission.issue,certify,seen,bind,Except.bind]
  unfold install
  split <;> rename_i eq
  · rw [ok] at eq
    contradiction
  · cases Except.ok.inj (eq.symm.trans ok)
    rfl

#print axioms rule_recovers
#print axioms law_recovers
#print axioms assemble_iff
#print axioms formed_iff
#print axioms covers_iff
#print axioms submitted
#print axioms offered

/-- The receiving signature is computed from its positions. A caller
does not propose the receiver or supply its acceptance. -/
def receiver (origin : Input e l) (p : Plan e R) (formed : p.Formed) : Reading p.language :=
  match eq : p.read with
  | .ok r => r
  | .error msg => by
    exfalso
    obtain ⟨_,ok⟩ := ((formed_iff origin p).mp formed).2
    rw [eq] at ok
    contradiction

theorem receiver_eq (origin : Input e l) (p : Plan e R) (formed : p.Formed) :
    p.read = .ok (p.receiver origin formed) := by
  unfold receiver
  split
  · assumption
  · rename_i err
    obtain ⟨_,ok⟩ := ((formed_iff origin p).mp formed).2
    rw [err] at ok
    contradiction

def installation (origin : Input e l) (p : Plan e R) (formed : p.Formed) : Installation e :=
  ⟨l,origin,R,p,p.receiver origin formed,p.receiver_eq origin formed⟩

theorem installation_iff (origin : Input e l) (c : Installation e) :
    (∃ o, certify origin R o = .ok c) ↔
      ∃ (p : Plan e R) (formed : p.Formed), c = p.installation origin formed := by
  constructor
  · rintro ⟨o,seen⟩
    obtain ⟨p,h,ok⟩ := next (x := assemble e R o) (f := install origin) seen
    unfold install at ok
    split at ok
    · contradiction
    · rename_i r read
      cases ok
      have formed := (formed_iff origin p).mpr ⟨⟨o,h⟩,r,read⟩
      refine ⟨p,formed,?_⟩
      cases Except.ok.inj ((receiver_eq origin p formed).symm.trans read)
      rfl
  · rintro ⟨p,formed,rfl⟩
    obtain ⟨o,h⟩ := ((formed_iff origin p).mp formed).1
    refine ⟨o,?_⟩
    simp only [certify,h,bind,Except.bind]
    unfold install
    split <;> rename_i eq
    · rw [p.receiver_eq origin formed] at eq
      contradiction
    · cases Except.ok.inj ((p.receiver_eq origin formed).symm.trans eq)
      rfl

#print axioms installation_iff

/-! ## Form declarations at their own positions before combining them -/

private theorem screen {α β γ : Type} (xs : List α) (ys : List β)
    (pair : α → β → γ) (p : α → Bool) (q : β → Bool) (f : γ → Bool)
    (agree : ∀ a b, f (pair a b) = (p a && q b)) :
    (xs.filter p).flatMap (fun x => (ys.filter q).map (pair x)) =
      (xs.flatMap fun x => ys.map (pair x)).filter f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons,List.flatMap_cons,List.filter_append,List.filter_map,← ih]
    cases hit : p x <;> simp [hit,Function.comp_def,agree]

private theorem sections_filter {α : Type} (xs : List (List α)) (p : α → Bool) :
    (xs.map (·.filter p)).sections = xs.sections.filter (·.all p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sections,ih]
    exact screen _ _ _ _ _ _ (by intro a b; simp [Bool.and_comm])

def acceptsAt {α β : Type} (test : α → Decode β) (check : β → Bool) (x : α) : Bool :=
  match test x with
  | .error _ => false
  | .ok y => check y

def keepRule {e : Entry} : ModuleReplay.Offer R → Bool :=
  acceptsAt (recogniseRule e R (spelling e)) fun r =>
    (ParametricImports.ordinaryRule (sortsOf e.language) r.emitted).isOk

def keepLaw {e : Entry} : LawOffer R → Bool :=
  acceptsAt (recogniseLaw e R (spelling e)) fun a =>
    (CollectionViews.equationScheme (sortsOf e.language) a.emitted).isOk

/-- Local formation and the signature checks for the emitted bodies.
The global check on original positions remains in the assembler. -/
def viable (e : Entry) (o : Offers R) :=
  o.rules.all (keepRule (e := e)) && o.laws.all (keepLaw (e := e))

def refineChoices (e : Entry) (opts : Alternatives R) : Alternatives R :=
  ⟨opts.rules.map (·.filter (keepRule (e := e))),opts.laws.map (·.filter (keepLaw (e := e)))⟩

/-- An empty menu leaves no tuple. In this case even the product of
the remaining nonempty menus can be skipped. -/
def combine (opts : Alternatives R) :=
  if opts.rules.any List.isEmpty || opts.laws.any List.isEmpty then [] else opts.enumerate

private theorem sufficient {α : Type} {xs : List α} {xss : List (List α)}
    (found : List.Forall₂ (· ∈ ·) xs xss) : xss.any List.isEmpty = false := by
  induction found with
  | nil => rfl
  | cons h _ ih => simp [List.ne_nil_of_mem h,ih]

theorem combine_eq (opts : Alternatives R) : combine opts = opts.enumerate := by
  unfold combine
  split
  · rename_i blocked
    symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro o found
    obtain ⟨rules,laws⟩ := (Alternatives.mem_iff ..).mp found
    simp [sufficient rules,sufficient laws] at blocked
  · rfl

/-- Pruning before the product gives exactly the surviving subsequence,
including multiplicities when two readings have the same spelling. -/
theorem product (opts : Alternatives R) :
    (refineChoices e opts).enumerate = opts.enumerate.filter (viable e) := by
  simp only [refineChoices,Alternatives.enumerate,sections_filter]
  exact screen _ _ _ _ _ _ fun _ _ => rfl

private theorem keep_all {α β : Type} (test : α → Decode β) (check : β → Bool)
    {xs : List α} {ys : List β} (ok : xs.mapM test = .ok ys) (valid : ∀ y ∈ ys, check y) :
    xs.all (acceptsAt test check) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,hit,tail⟩ := next ok
    obtain ⟨zs,more,out⟩ := next tail
    cases out
    obtain ⟨seen,rest⟩ := List.forall_mem_cons.mp valid
    exact Bool.and_eq_true_iff.mpr ⟨by simp [acceptsAt,hit,seen],ih more rest⟩

theorem keeps {o : Offers R} (orig : Input e l) {c : Installation e}
    (seen : certify orig R o = .ok c) : viable e o := by
  obtain ⟨p,checked,ok⟩ := next (x := assemble e R o) (f := install orig) seen
  have good : p.Formed := by
    refine (formed_iff orig p).mpr ⟨⟨o,checked⟩,?_⟩
    unfold install at ok
    split at ok
    · contradiction
    · exact ⟨_,by assumption⟩
  unfold assemble at checked
  obtain ⟨rs,rules,tail⟩ := next checked
  obtain ⟨ls,laws,done⟩ := next tail
  unfold plan at done
  split at done
  · split at done
    · cases done
      refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
      · exact keep_all _ (fun r : RuleSite e R =>
          (ParametricImports.ordinaryRule (sortsOf e.language) r.emitted).isOk) rules (by
            intro r here
            obtain ⟨_,h⟩ := good.2.2 r here
            rw [h]
            rfl)
      · exact keep_all _ (fun a : LawSite e R =>
          (CollectionViews.equationScheme (sortsOf e.language) a.emitted).isOk) laws (by
            intro a here
            obtain ⟨_,h⟩ := good.2.1 a here
            rw [h]
            rfl)
    · contradiction
  · contradiction

end Plan

variable {e}

/-- Eliminate an invalid formation at its position, before taking the
product over the rest of the language. -/
def Signature.atLevel (s : Signature e) (n : Nat) : List (Submission e) :=
  (Plan.combine (Plan.refineChoices e (alternatives e s.proposals n))).map (Submission.mk s.input s.origin s.proposals)

theorem Signature.fixed (s : Signature e) {n : Nat} {x : Submission e}
    (seen : x ∈ s.atLevel n) : x.signature = s := by
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp seen
  rfl

/-- The order and multiplicity of the checked declarations at each
finite level are unchanged by generating only usable choices. -/
theorem Signature.admitted (s : Signature e) (n : Nat) :
    (s.atLevel n).filterMap AuthoredCompilation.admit =
      ((alternatives e s.proposals n).enumerate.map
        (Submission.mk s.input s.origin s.proposals)).filterMap AuthoredCompilation.admit := by
  rw [Signature.atLevel,Plan.combine_eq,Plan.product,List.filterMap_map,List.filterMap_map,List.filterMap_filter]
  congr 1
  funext o
  simp only [Function.comp_apply]
  split
  · rfl
  · rename_i refused
    unfold AuthoredCompilation.admit
    split
    · rfl
    · rename_i issued
      exact (refused (Plan.keeps s.origin issued)).elim

#print axioms Signature.admitted

theorem Submission.reached (x : Submission e) {c : Installation e}
    (ok : x.issue = .ok c) :
    ∃ n, ∀ k ≥ n, x ∈ x.signature.atLevel k := by
  obtain ⟨p,hp,_⟩ := next (x := assemble e x.proposals x.choices)
    (f := install x.origin) ok
  obtain ⟨n,later⟩ := simultaneously e x.proposals hp
  refine ⟨n,fun k le => ?_⟩
  apply List.mem_map.mpr
  refine ⟨x.choices,?_,rfl⟩
  rw [Plan.combine_eq,Plan.product]
  exact List.mem_filter.mpr ⟨(Alternatives.mem_iff ..).mpr (later k le),Plan.keeps x.origin ok⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation

#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation.simultaneously
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation.Submission.reached
