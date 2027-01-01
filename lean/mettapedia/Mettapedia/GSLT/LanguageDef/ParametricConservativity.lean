module

public import Mettapedia.GSLT.LanguageDef.ParametricSignature
public import Mettapedia.GSLT.LanguageDef.BindingSignature
public import Mettapedia.OSLF.Syntax.SignatureMorphismReadback

/-!
# Conservativity on ordinary binding signatures

When all sort constructors are nullary and no parameters are in scope,
the closed sorts are exactly the original type expressions. Constructor
occurrences preserve field names, binding scopes and declaration membership.
A variadic operator ranges over its actual binding or collection arity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Parametric.Ordinary
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax
open BindingSyntax (ParameterScope ParameterScopes signatureOf)
open WellSorted (HasType FreeTypeContext UsesBareCollection)

/-- `BindingSyntax` uses type expressions over arbitrary base names. -/
def nullary : Sorts := fun _ => some 0

def embed {V : Type} (t : TypeExpr) : Ty nullary V :=
  ⟨.ofTypeExpr t, by
    induction t <;> simp_all [SortExpr.ofTypeExpr, SortExpr.formed, nullary]⟩

@[simp] theorem embed_subst {V W : Type} (σ : V → Ty nullary W) (t : TypeExpr) :
    (embed t).subst σ = embed t := by
  ext; simp [Ty.subst, embed]

theorem embed_injective {V : Type} : Function.Injective (embed (V := V)) := by
  intro t u same
  have eq : (SortExpr.ofTypeExpr t : SortExpr V) = SortExpr.ofTypeExpr u :=
    congrArg Ty.expr same
  have ht := (SortExpr.toTypeExpr?_iff (V := V) (SortExpr.ofTypeExpr t) t).mpr rfl
  have hu := (SortExpr.toTypeExpr?_iff (V := V) (SortExpr.ofTypeExpr t) u).mpr eq
  exact Option.some.inj (ht.symm.trans hu)

theorem read_exists (s : SortExpr Empty) (ok : s.formed nullary (fun _ => true)) :
    ∃ t, s.toTypeExpr? = some t := by
  induction s using SortExpr.structuralCases with
  | variableCase x => exact nomatch x
  | constructorCase c as _ =>
    simp only [SortExpr.formed, Bool.and_eq_true, beq_iff_eq, nullary, Option.some.injEq] at ok
    have size : as = [] := List.length_eq_zero_iff.mp ok.1.symm
    subst as
    exact ⟨.base c,rfl⟩
  | arrowCase a b i j =>
    simp only [SortExpr.formed, Bool.and_eq_true] at ok
    obtain ⟨u,hu⟩ := i ok.1
    obtain ⟨v,hv⟩ := j ok.2
    exact ⟨.arrow u v, by simp [SortExpr.toTypeExpr?,hu,hv]⟩
  | binderCase a i =>
    obtain ⟨u,hu⟩ := i (by simpa only [SortExpr.formed] using ok)
    exact ⟨.multiBinder u, by simp [SortExpr.toTypeExpr?,hu]⟩
  | collectionCase k a i =>
    obtain ⟨u,hu⟩ := i (by simpa only [SortExpr.formed] using ok)
    exact ⟨.collection k u, by simp [SortExpr.toTypeExpr?,hu]⟩

def readSort (s : Ty nullary Empty) : TypeExpr :=
  s.expr.toTypeExpr?.get (Option.isSome_iff_exists.mpr (read_exists s.expr s.valid))

@[simp] theorem embed_readSort (s : Ty nullary Empty) : embed (readSort s) = s :=
  Ty.ext ((SortExpr.toTypeExpr?_iff s.expr _).mp (Option.some_get _).symm).symm

@[simp] theorem readSort_embed (s : TypeExpr) : readSort (embed s) = s :=
  embed_injective (V := Empty) (embed_readSort _)

/-- Original scopes supply the arities. Labels are retained independently
of these arities, even when two binders share a spelling. -/
def slot {V : Type} (p : TermParam) (binders : List TypeExpr) (body : TypeExpr) :
    Field (Ty nullary V) :=
  ⟨p.bodyName,binders.mapIdx (fun i t => (p.binderNames.reverse[i]?,embed t)), embed body⟩

def slots {V : Type} : {ps : List TermParam} → {as : List (List TypeExpr × TypeExpr)} →
    ParameterScopes ps as → List (Field (Ty nullary V))
  | _, _, .nil => []
  | _, _, @ParameterScopes.cons p _ bs t _ _ rest => slot p bs t :: slots rest

theorem slot_arity {V} (p : TermParam) (bs : List TypeExpr) (t : TypeExpr) :
    (slot (V := V) p bs t).arity = (bs.map embed,embed t) := by
  simp only [slot, Field.arity, Prod.mk.injEq, and_true]
  apply List.ext_getElem <;> simp

theorem slots_arity {V} (σ : Parameter [] → Ty nullary V)
    {ps : List TermParam} {as : List (List TypeExpr × TypeExpr)}
    (scopes : ParameterScopes ps as) :
    ((slots scopes).map (Field.map (Ty.subst σ))).map Field.arity = mapArities embed as := by
  induction scopes with
  | nil => rfl
  | cons _ _ ih =>
    simp only [slots, List.map_cons, ih, Field.arity_map, slot_arity]
    simp [mapArities, mapArity, Function.comp_def]

variable {L : LanguageDef.Source}

/-- The possible authored applications, including a bare collection of
any length accepted by the original signature. -/
inductive Site (L : LanguageDef.Source) where
  | term (r : GrammarRule) (member : r ∈ L.terms) (ordinary : ¬ UsesBareCollection r)
      {as : List (List TypeExpr × TypeExpr)} (scopes : ParameterScopes r.params as)
  | bare (r : GrammarRule) (member : r ∈ L.terms)
      (name : String) (k : CollType) (e : TypeExpr)
      (shape : r.bareParams = [.simple name (.collection k e)]) (n : Nat)

def entry : Site L → Scheme nullary Constructor
  | .term r _ _ scopes =>
      ⟨[], .nil, ⟨r.label, slots scopes, embed (.base r.category), r.syntaxPattern⟩⟩
  | .bare r _ name _ e _ n =>
      ⟨[], .nil, ⟨r.label, List.replicate n ⟨name,[],embed e⟩, embed (.base r.category),
        r.syntaxPattern⟩⟩

abbrev constructors (L : LanguageDef.Source) : Schemes nullary Constructor := ⟨Site L,entry⟩

abbrev signature (L : LanguageDef.Source) := Constructor.signature (constructors L) Empty

abbrev Op (L : LanguageDef.Source) := Constructor.Operator (constructors L) Empty

theorem no_parameters (s : Site L) (x : Parameter (entry s).names) : False := by
  obtain ⟨n,h⟩ := x
  cases s <;> simp [entry] at h

def use (s : Site L) : Op L :=
  .declared ⟨s, fun x => False.elim (no_parameters s x)⟩

def sendOp {s : TypeExpr} : BindingSyntax.Operator L s → Op L
  | .constructor r m h scopes => use (.term r m h scopes)
  | .collectionConstructor r m name k e h n => use (.bare r m name k e h n)
  | .lambda a b => .lambda (embed a) (embed b)
  | .multiLambda a b n => .multiLambda (embed a) (embed b) n
  | .subst a b => .substitute (embed a) (embed b)
  | .collection k a n => .collection k (embed a) n

theorem sendOp_result {t : TypeExpr} (o : BindingSyntax.Operator L t) :
    (sendOp o).result = embed t := by
  cases o <;>
    simp [sendOp, use, Constructor.Operator.result, Constructor.resultAt, constructors, entry] <;> rfl

theorem sendOp_arity {t : TypeExpr} (o : BindingSyntax.Operator L t) :
    (sendOp o).arity = mapArities embed ((signatureOf L).arity o) := by
  cases o with
  | constructor r _ _ ps => exact slots_arity _ ps
  | _ =>
    simp [sendOp, use, Constructor.Operator.arity, mapArities, mapArity,
      Occurrence.fields, Occurrence.arity, constructors, entry, Field.map, Field.arity]

/-- Every primitive of the ordinary syntax has its original binding arity
over the embedded sorts. -/
def inclusion (L : LanguageDef.Source) : SigMor (signatureOf L) (signature L) where
  sortMap := embed
  opMap o := ⟨sendOp o, sendOp_result o⟩
  carriesArity := sendOp_arity

def readSite : Site L → Σ t, BindingSyntax.Operator L t
  | .term r m h scopes => ⟨_, .constructor r m h scopes⟩
  | .bare r m name k e h n => ⟨_, .collectionConstructor r m name k e h n⟩

def readOp : Op L → Σ t, BindingSyntax.Operator L t
  | .declared o => readSite o.index
  | .lambda a b => ⟨_,.lambda (readSort a) (readSort b)⟩
  | .multiLambda a b n => ⟨_,.multiLambda (readSort a) (readSort b) n⟩
  | .substitute a b => ⟨_,.subst (readSort a) (readSort b)⟩
  | .collection k a n => ⟨_,.collection k (readSort a) n⟩

@[simp] theorem readOp_sendOp {t : TypeExpr} (o : BindingSyntax.Operator L t) :
    readOp (sendOp o) = ⟨t,o⟩ := by
  cases o <;> simp only [sendOp, readOp, use, readSite] <;> repeat rw [readSort_embed]

@[simp] theorem sendOp_readOp (o : Op L) : sendOp (readOp o).2 = o := by
  cases o with
  | declared occ =>
    obtain ⟨site, σ⟩ := occ
    have same : σ = fun x => False.elim (no_parameters site x) :=
      funext fun x => False.elim (no_parameters site x)
    subst σ
    cases site <;> rfl
  | _ => simp [readOp, sendOp]

def select {t : TypeExpr} (o : (signature L).Op (embed t)) : BindingSyntax.Operator L t :=
  let p := readOp o.val
  have h : p.1 = t := embed_injective (V := Empty)
    ((sendOp_result p.2).symm.trans (by simp [p, o.property]))
  h ▸ p.2

theorem selected {t : TypeExpr} (o : (signature L).Op (embed t)) :
    (⟨t, select o⟩ : Σ u, BindingSyntax.Operator L u) = readOp o.val := by
  have moved {a b : TypeExpr} (v : BindingSyntax.Operator L a) (h : a = b) :
      (⟨b,h ▸ v⟩ : Σ s, BindingSyntax.Operator L s) = ⟨a,v⟩ := by cases h; rfl
  exact moved (readOp o.val).2 _

/-- All operations at an embedded result sort have a unique source. -/
def reader (L : LanguageDef.Source) : (inclusion L).OperatorReader where
  read o := some (select o)
  projects := by
    intro t o p h
    obtain rfl := Option.some.inj h
    apply Subtype.ext
    exact (congrArg (fun x : Σ t, BindingSyntax.Operator L t => sendOp x.2)
      (selected o)).trans (sendOp_readOp o.val)

theorem reader_roundtrip {t : TypeExpr} (o : BindingSyntax.Operator L t) :
    (reader L).read ((inclusion L).opMap o) = some o := by
  have h := (selected (L := L) ((inclusion L).opMap o)).trans (readOp_sendOp o)
  exact congrArg some (eq_of_heq (Sigma.mk.inj h).2)

open SigMor.OperatorReader

/-- All the introduced terms can be projected to their original syntax. -/
def project {Γ : List TypeExpr} {s : TypeExpr}
    (t : Term (signature L) (Γ.map embed) (embed s)) : Term (signatureOf L) Γ s :=
  (readTerm (inclusion L) (reader L) t).get (Option.isSome_iff_exists.mpr
    (readTerm_complete (inclusion L) (reader L) embed_injective (fun o => ⟨select o,rfl⟩) t))

/-- Original and parameter-free terms coincide bijectively at *every*
ambient context. Both maps are executable. -/
def terms (L : LanguageDef.Source) (Γ : List TypeExpr) (s : TypeExpr) :
    Term (signatureOf L) Γ s ≃ Term (signature L) (Γ.map embed) (embed s) where
  toFun := (inclusion L).onTerm
  invFun := project
  left_inv t := by
    apply Option.some.inj
    exact (Option.some_get _).trans (readTerm_roundtrip (inclusion L) (reader L) reader_roundtrip t)
  right_inv t := readTerm_projects (inclusion L) (reader L) _ _ (Option.some_get _).symm

/-- The extension is conservative also on terms with contextual
metavariables. Every dependency list is taken through the same map. -/
theorem schemas_bijective (L : LanguageDef.Source) (metas : List (MetaArity (signatureOf L)))
    (Γ : List TypeExpr) (s : TypeExpr) :
    Function.Bijective (((inclusion L).withMetas metas).onTerm (Γ := Γ) (s := s)) := by
  let F := inclusion L
  let r := reader L
  refine ⟨onTerm_injective (F.withMetas metas) (r.withMetas F metas)
    (withMetas_roundtrip F r reader_roundtrip metas), ?_⟩
  intro t
  obtain ⟨u,h⟩ := readWithMetas_complete F r embed_injective
    (fun o => ⟨select o,rfl⟩) metas t
  exact ⟨u, readTerm_projects _ _ _ _ h⟩

/-- This covers the full ordinary closed sorting judgment, including
named binders, variadic binders, substitutions and bare collections. -/
theorem typed_iff (L : LanguageDef.Source) (Γ : List TypeExpr) (p : Pattern) (s : TypeExpr) :
    HasType L FreeTypeContext.empty Γ p s ↔
      ∃ t : Term (signature L) (Γ.map embed) (embed s),
        BindingSyntax.SourceReadback.check (project t) p = true := by
  rw [BindingSyntax.SourceReadback.typed_iff_receipt]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨terms L Γ s t, by
      change BindingSyntax.SourceReadback.check ((terms L Γ s).symm (terms L Γ s t)) p = true
      rwa [Equiv.symm_apply_apply]⟩
  · exact fun ⟨t,h⟩ => ⟨project t,h⟩

end Mettapedia.GSLT.LanguageDef.Parametric.Ordinary
