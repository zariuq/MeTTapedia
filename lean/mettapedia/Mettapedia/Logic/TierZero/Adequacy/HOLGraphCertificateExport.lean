module

public import Mettapedia.Logic.TierZero.Adequacy.HOLSharedCertificate
public import Mettapedia.Logic.TierZero.Adequacy.HOLGraphInferenceReplay
public import Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArenaEncoding
public import Mettapedia.Languages.OpenTheory.SyntaxEncoding

public meta import Mettapedia.Logic.TierZero.Adequacy.HOLSharedCertificate
import all Mettapedia.Logic.TierZero.Adequacy.HOLSharedCertificate
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLGraphInferenceReplay
import all Mettapedia.Logic.TierZero.Adequacy.HOLGraphInferenceReplay
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArenaEncoding
import all Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArenaEncoding
public meta import Mettapedia.Languages.OpenTheory.SyntaxEncoding
import all Mettapedia.Languages.OpenTheory.SyntaxEncoding
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
public section

/-! Addressed export of ordinary HOL Light proof receipts. The emitter does
not execute a primitive to fill its claimed result. It keeps submitted proof
positions, named substitution syntax, and the complete theorem support. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOLGraphCertificateExport

open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.OSLF.Binding.WireCodec.Binary
open HOLGraphInference ProofExecution

private theorem monoMap {f h : α → Option β} (mono : ∀ a b, f a = some b → h a = some b)
    {xs : List α} {ys : List β} (ok : xs.mapM f = some ys) : xs.mapM h = some ys := by
  induction xs generalizing ys with
  | nil => simpa using ok
  | cons x xs ih =>
    cases hb : f x with
    | none => simp [List.mapM_cons,hb] at ok
    | some b =>
      cases hs : xs.mapM f with
      | none => simp [List.mapM_cons,hb,hs] at ok
      | some bs =>
        have same : b::bs = ys := by simpa [List.mapM_cons,hb,hs] using ok
        simp [List.mapM_cons,mono x b hb,ih hs,same]


private theorem monoRead {α : Type} {s : HOLSyntaxArena.Cache} (g : HOLSyntaxArena.Growth s)
    (f : HOLSyntaxArena.Value → Option α) {i : Nat} {a : α} (ok : s[i]?.bind f = some a) :
    g.target[i]?.bind f = some a := by
  obtain ⟨v,hv,ok⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨_,g.retains hv,ok⟩

private theorem monoTy (g : HOLSyntaxArena.Growth s) {i t} (ok : HOLSyntaxArena.readTy s i = some t) : HOLSyntaxArena.readTy g.target i = some t :=
  monoRead g _ ok
private theorem monoConst (g : HOLSyntaxArena.Growth s) {i c} (ok : HOLSyntaxArena.readConst s i = some c) :
    HOLSyntaxArena.readConst g.target i = some c := monoRead g _ ok
private theorem monoClosed (g : HOLSyntaxArena.Growth s) {i t} (ok : HOLSyntaxArena.readClosed s i = some t) :
    HOLSyntaxArena.readClosed g.target i = some t := monoRead g _ ok

private theorem monoNamed (g : HOLSyntaxArena.Growth s) {p r t} (ok : readNamed s p r = some t) :
    readNamed g.target p r = some t := by
  cases r with
  | var n i =>
    obtain ⟨ty,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    simpa [readNamed, monoTy g h] using rest
  | const c i =>
    obtain ⟨o,ho,ty,ht,h⟩ := (by simpa [readNamed,Option.bind_eq_some_iff] using ok)
    subst t
    simp [readNamed,monoConst g ho,monoTy g ht]
  | app f x => exact ok
  | abs n i b =>
    obtain ⟨ty,ht,rest⟩ := Option.bind_eq_some_iff.mp ok
    simpa [readNamed,monoTy g ht] using rest

private theorem monoSeq (g : HOLSyntaxArena.Growth s) {r x} (ok : readSequent s r = some x) :
    readSequent g.target r = some x := by
  obtain ⟨hs,c,h1,h2,rest⟩ := (readSequent_iff ..).mp ok
  exact (readSequent_iff ..).mpr ⟨hs,c,monoMap (fun _ _ => monoClosed g) h1,monoClosed g h2,rest⟩

private theorem monoTable (g : HOLSyntaxArena.Growth s) {db db' : Tables} {row : TableRow}
    (ok : row.apply s db = some db') : row.apply g.target db = some db' := by
  cases row with
  | named r =>
    obtain ⟨v,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    simpa [TableRow.apply,pushNamed,monoNamed g h] using rest
  | sequent r =>
    obtain ⟨v,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    simpa [TableRow.apply,pushSequent,monoSeq g h] using rest
  | theoremRow _ => exact ok

private theorem monoTables (g : HOLSyntaxArena.Growth s) (rows : List TableRow) (db db' : Tables)
    (ok : rows.foldlM (fun d r => r.apply s d) db = some db') :
    rows.foldlM (fun d r => r.apply g.target d) db = some db' := by
  induction rows generalizing db with
  | nil => exact ok
  | cons r rs ih =>
    obtain ⟨d,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    exact Option.bind_eq_some_iff.mpr ⟨d,monoTable g h,ih _ tail⟩

structure Store where
  arena : HOLSyntaxArena.Growth #[]
  tableRows : List TableRow
  db : Tables
  valid : readTables arena.target tableRows = some db

def Store.empty : Store := ⟨HOLSyntaxArena.Growth.stay #[], [], {}, rfl⟩

def Store.atoms (s : Store) (g : HOLSyntaxArena.Growth s.arena.target) : Store :=
  ⟨s.arena.next g,s.tableRows,s.db,monoTables g _ _ _ s.valid⟩

def Store.table (s : Store) (r : TableRow) (db : Tables) (ok : r.apply s.arena.target s.db = some db) :
    Store := ⟨s.arena,s.tableRows ++ [r],db,by
      have h := s.valid
      unfold readTables at h ⊢
      simpa [List.foldlM_append,h] using ok⟩

inductive Object
  | ty (t : Ty) | const (c : Const) | closed (t : CanonicalTerm)
  | named (t : SourceTerm) | sequent (s : Sequent) | thm (t : Theorem)

def Has (s : Store) (i : Nat) : Object → Prop
  | .ty t => HOLSyntaxArena.readTy s.arena.target i = some t
  | .const c => HOLSyntaxArena.readConst s.arena.target i = some c
  | .closed t => HOLSyntaxArena.readClosed s.arena.target i = some t
  | .named t => s.db.named[i]? = some t
  | .sequent q => s.db.sequents[i]? = some q
  | .thm t => s.db.theorems[i]? = some t

def Extends (s t : Store) := ∀ {i o}, Has s i o → Has t i o

structure Emission (s : Store) (o : Object) where
  store : Store
  later : Extends s store
  id : Nat
  found : Has store id o

private def Emission.after (e : Emission s o) (inc : Extends r s) : Emission r o :=
  ⟨e.store, fun h => e.later (inc h), e.id, e.found⟩

private theorem retainsAtoms (s : Store) (g : HOLSyntaxArena.Growth s.arena.target) :
    Extends s (s.atoms g) := by
  intro i o h
  cases o with
  | ty t => exact monoTy g h
  | const c => exact monoConst g h
  | closed t => exact monoClosed g h
  | named _ | sequent _ | thm _ => exact h

def putTy (s : Store) (t : Ty) : Emission s (.ty t) :=
  let e := HOLSyntaxArena.emitType s.arena.target t
  ⟨s.atoms e.growth, fun h => retainsAtoms s e.growth h, e.root.id, HOLSyntaxArena.read_encoded_type ..⟩

def putClosed (s : Store) (t : CanonicalTerm) : Emission s (.closed t) :=
  let e := HOLSyntaxArena.encodeClosed s.arena.target t
  ⟨s.atoms e.growth, fun h => retainsAtoms s e.growth h, e.root.id, HOLSyntaxArena.read_encoded_closed ..⟩

def putConst (s : Store) (c : Const) : Emission s (.const c) :=
  let e := HOLSyntaxArena.emit s.arena.target (.constSymbol c) .nil (.const c) rfl
  ⟨s.atoms e.growth, fun h => retainsAtoms s e.growth h, e.root.id, by
    change HOLSyntaxArena.readConst e.growth.target e.root.id = some c
    simp [HOLSyntaxArena.readConst,e.root.found]⟩

private theorem old {xs : Array α} {i : Nat} {x : α} (ok : xs[i]? = some x) (v : α) :
    (xs.push v)[i]? = some x := by
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp ok
  simpa [eq] using (Array.getElem?_push_lt (x := v) bound)

def appendNamed (s : Store) (r : NamedRow) (t : SourceTerm) (ok : readNamed s.arena.target s.db.named r = some t) :
    Emission s (.named t) :=
  let db := {s.db with named := s.db.named.push t}
  let next := s.table (.named r) db (by simp [TableRow.apply,pushNamed,ok,db])
  ⟨next, by
    intro i o h
    cases o <;> first | exact h | exact old h t,
    s.db.named.size,by change (s.db.named.push t)[s.db.named.size]? = some t; simp⟩

def appendSequent (s : Store) (r : SequentRow) (q : Sequent) (ok : readSequent s.arena.target r = some q) :
    Emission s (.sequent q) :=
  let db := {s.db with sequents := s.db.sequents.push q}
  let next := s.table (.sequent r) db (by simp [TableRow.apply,pushSequent,ok,db])
  ⟨next, by
    intro i o h
    cases o <;> first | exact h | exact old h q,
    s.db.sequents.size,by change (s.db.sequents.push q)[s.db.sequents.size]? = some q; simp⟩

def appendTheorem (s : Store) (r : TheoremRow) (t : Theorem) (ok : readTheorem s.db.sequents r = some t) :
    Emission s (.thm t) :=
  let db := {s.db with theorems := s.db.theorems.push t}
  let next := s.table (.theoremRow r) db (by simp [TableRow.apply,pushTheorem,ok,db])
  ⟨next, by
    intro i o h
    cases o <;> first | exact h | exact old h t,
    s.db.theorems.size,by change (s.db.theorems.push t)[s.db.theorems.size]? = some t; simp⟩

def putNamed (s : Store) : (t : SourceTerm) → Emission s (.named t)
  | .var n ty =>
    let e := putTy s ty
    (appendNamed e.store (.var n e.id) _ (by simp [readNamed,show HOLSyntaxArena.readTy _ _ = _ from e.found])).after e.later
  | .const c ty =>
    let a := putConst s c
    let e := putTy a.store ty
    (appendNamed e.store (.const a.id e.id) _ (by simp [readNamed,
      show HOLSyntaxArena.readConst _ _ = _ from e.later a.found,show HOLSyntaxArena.readTy _ _ = _ from e.found])).after
      (fun h => e.later (a.later h))
  | .app f x =>
    let a := putNamed s f
    let b := putNamed a.store x
    (appendNamed b.store (.app a.id b.id) _ (by simp [readNamed,
      show b.store.db.named[a.id]? = _ from b.later a.found,show b.store.db.named[b.id]? = _ from b.found])).after
      (fun h => b.later (a.later h))
  | .abs n ty t =>
    let a := putTy s ty
    let b := putNamed a.store t
    (appendNamed b.store (.abs n a.id b.id) _ (by simp [readNamed,
      show HOLSyntaxArena.readTy _ _ = _ from b.later a.found,show b.store.db.named[b.id]? = _ from b.found])).after
      (fun h => b.later (a.later h))

structure Emissions (s : Store) (os : List Object) where
  store : Store
  later : Extends s store
  ids : List Nat
  found : List.Forall₂ (Has store) ids os

def putList (k : α → Object) (one : (s : Store) → (a : α) → Emission s (k a)) (s : Store) :
    (xs : List α) → Emissions s (xs.map k)
  | [] => ⟨s,fun h => h,[],.nil⟩
  | x::xs =>
    let e := one s x
    let es := putList k one e.store xs
    ⟨es.store,fun h => es.later (e.later h), e.id :: es.ids,.cons (es.later e.found) es.found⟩

private theorem selected {α : Type} {s : Store} {get : Nat → Option α} {k : α → Object}
    (read : ∀ i x, Has s i (k x) → get i = some x) {ids : List Nat} {xs : List α}
    (found : List.Forall₂ (Has s) ids (xs.map k)) : ids.mapM get = some xs := by
  induction xs generalizing ids with
  | nil => cases found; rfl
  | cons x xs ih =>
    cases found with
    | cons h hs => simp [List.mapM_cons,read _ _ h,ih hs]

def putSequent (s : Store) (q : Sequent) : Emission s (.sequent q) :=
  let hs := q.hyp.sort (encodedLe SyntaxEncoding.canonicalCodec)
  let c := putClosed s q.concl
  let es := putList Object.closed putClosed c.store hs
  (appendSequent es.store ⟨es.ids,c.id⟩ q ((readSequent_iff ..).mpr ⟨hs,q.concl,
    selected (s := es.store) (k := Object.closed) (get := HOLSyntaxArena.readClosed es.store.arena.target) (fun _ _ h => h) es.found,es.later c.found,Finset.sort_nodup .., (Finset.sort_toFinset ..).symm,rfl⟩)).after
      (fun h => es.later (c.later h))

def putTheorem (s : Store) (t : Theorem) : Emission s (.thm t) :=
  let ax := t.axioms.sort (encodedLe SyntaxEncoding.sequentCodec)
  let main := putSequent s t.sequent
  let es := putList Object.sequent putSequent main.store ax
  (appendTheorem es.store ⟨main.id,es.ids⟩ t ((readTheorem_iff ..).mpr ⟨t.sequent,ax,es.later main.found,
    selected (s := es.store) (k := Object.sequent) (get := fun i => es.store.db.sequents[i]?) (fun _ _ h => h) es.found,Finset.sort_nodup ..,by simpa [ax] using t.axiomsBoolean,rfl,
    (Finset.sort_toFinset ..).symm⟩)).after (fun h => es.later (main.later h))

private structure Pairs (s : Store) (get : Store → Nat × Nat → Option α) (xs : List α) where
  store : Store
  later : Extends s store
  ids : List (Nat × Nat)
  reads (t : Store) (f : Extends store t) : ids.mapM (get t) = some xs

private structure Pair (s : Store) (get : Store → Nat × Nat → Option α) (x : α) where
  store : Store
  later : Extends s store
  ids : Nat × Nat
  reads (t : Store) (f : Extends store t) : get t ids = some x

private def pairs (get : Store → Nat × Nat → Option α)
    (one : (s : Store) → (x : α) → Pair s get x) (s : Store) : (xs : List α) → Pairs s get xs
  | [] => ⟨s,fun h => h,[],fun _ _ => rfl⟩
  | x::xs =>
    let a := one s x
    let bs := pairs get one a.store xs
    ⟨bs.store,fun h => bs.later (a.later h), a.ids :: bs.ids,by
      intro t f
      have ha : get t a.ids = some x := a.reads t (fun h => f (bs.later h))
      simp [List.mapM_cons,ha,bs.reads t f]⟩

private abbrev getTypePair (s : Store) := readTypeMaplet s.arena.target
private abbrev getTermPair (s : Store) := readTermMaplet s.db

private def putTypePair (s : Store) (x : Ty × Ty) : Pair s getTypePair x :=
  let a := putTy s x.1
  let b := putTy a.store x.2
  ⟨b.store,fun h => b.later (a.later h),(a.id,b.id),by
    intro t f
    simp [getTypePair,readTypeMaplet,
      show HOLSyntaxArena.readTy t.arena.target a.id = _ from f (b.later a.found),
      show HOLSyntaxArena.readTy t.arena.target b.id = _ from f b.found]⟩

private theorem recheck (x : CheckedSourceTerm) : ExportReplay.checkedSource? x.source = some x := by
  cases x with
  | mk src ty h =>
    unfold ExportReplay.checkedSource?
    split <;> rename_i eq
    · simp [h] at eq
    · have ht := Option.some.inj (eq.symm.trans h)
      cases ht
      rfl

private def putTermPair (s : Store) (x : SourceSubstitution.TermMaplet) : Pair s getTermPair x :=
  let a := putNamed s x.1.source
  let b := putNamed a.store x.2
  ⟨b.store,fun h => b.later (a.later h),(a.id,b.id),by
    intro t f
    simp [getTermPair,readTermMaplet,
      show t.db.named[a.id]? = _ from f (b.later a.found),
      show t.db.named[b.id]? = _ from f b.found,recheck]⟩

structure Request (s : Store) (w : RuleRequest) (ps : List Nat) where
  store : Store
  later : Extends s store
  op : Op
  edges : ps.length = w.premises.length → op.parents = ps
  reads (t : Store) (f : Extends store t) :
    op.withPremises t.arena.target t.db w.premises = some ⟨w,rfl⟩

private theorem zeroParents {xs : List Nat} (h : xs.length = 0) : [] = xs := by cases xs <;> simp_all
private theorem oneParent {xs : List Nat} (h : xs.length = 1) : [xs.getD 0 0] = xs := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
  rfl
private theorem twoParents {xs : List Nat} (h : xs.length = 2) : [xs.getD 0 0,xs.getD 1 0] = xs := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    have len : xs.length = 1 := by simpa using h
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    rfl

/-- An operation carries its actual syntactic request, including unvalidated,
ordered substitution maplets. The arity law identifies exactly when it can
also carry the incoming list of premise positions. -/
def putRequest (s : Store) (ps : List Nat) : (w : RuleRequest) → Request s w ps
  | .inference (.refl v) =>
    let a := putClosed s v
    ⟨a.store,a.later,.refl a.id,zeroParents,by
      intro t f
      simp [Op.withPremises,RuleRequest.premises,InferenceRequest.premises,
        show HOLSyntaxArena.readClosed t.arena.target a.id = _ from f a.found]⟩
  | .inference (.assume v) =>
    let a := putClosed s v
    ⟨a.store,a.later,.assume a.id,zeroParents,by
      intro t f
      simp [Op.withPremises,RuleRequest.premises,InferenceRequest.premises,
        show HOLSyntaxArena.readClosed t.arena.target a.id = _ from f a.found]⟩
  | .inference (.beta v) =>
    let a := putNamed s v.source
    ⟨a.store,a.later,.beta a.id,zeroParents,by
      intro t f
      simp [Op.withPremises,RuleRequest.premises,InferenceRequest.premises,
        show t.db.named[a.id]? = _ from f a.found,recheck]⟩
  | .inference (.abs v p) =>
    let a := putTy s v.ty
    ⟨a.store,a.later,.abs v.name a.id (ps.getD 0 0),oneParent,by
      intro t f
      simp [Op.withPremises,RuleRequest.premises,InferenceRequest.premises,
        show HOLSyntaxArena.readTy t.arena.target a.id = _ from f a.found]⟩
  | .inference (.instType es p) =>
    let a := pairs getTypePair putTypePair s es
    ⟨a.store,a.later,.instType a.ids (ps.getD 0 0),oneParent,by
      intro t f
      simp [Op.withPremises,RuleRequest.premises,InferenceRequest.premises,a.reads t f]⟩
  | .inference (.inst es p) =>
    let a := pairs getTermPair putTermPair s es
    ⟨a.store,a.later,.inst a.ids (ps.getD 0 0),oneParent,by
      intro t f
      simp [Op.withPremises,RuleRequest.premises,InferenceRequest.premises,a.reads t f]⟩
  | .inference (.trans p q) =>
    ⟨s,fun h => h,.trans (ps.getD 0 0) (ps.getD 1 0),twoParents,fun _ _ => rfl⟩
  | .inference (.mkComb p q) =>
    ⟨s,fun h => h,.mkComb (ps.getD 0 0) (ps.getD 1 0),twoParents,fun _ _ => rfl⟩
  | .inference (.eqMp p q) =>
    ⟨s,fun h => h,.eqMp (ps.getD 0 0) (ps.getD 1 0),twoParents,fun _ _ => rfl⟩
  | .inference (.deductAntisym p q) =>
    ⟨s,fun h => h,.deductAntisym (ps.getD 0 0) (ps.getD 1 0),twoParents,fun _ _ => rfl⟩
  | .axiom q =>
    let a := putSequent s q
    ⟨a.store,a.later,.axiom a.id,zeroParents,by
      intro t f
      simp [Op.withPremises,RuleRequest.premises,show t.db.sequents[a.id]? = _ from f a.found]⟩

/-- Structural source condition. No axiom policy, rule side condition,
correct conclusion or successful root is required. -/
def linked (prior : Array Theorem) : List Receipt → Bool
  | [] => true
  | r :: rs => decide (Mettapedia.Logic.DerivationGraph.lookupPremises prior r.parents =
      some r.witness.premises) && linked (prior.push r.conclusion) rs

structure Tape (s : Store) (prior : Array Theorem) (rs : List Receipt) where
  store : Store
  later : Extends s store
  nodes : List HOLGraphInference.Node
  projects (t : Store) (ext : Extends store t) (h : linked prior rs = true) :
    projectFrom t.arena.target t.db prior nodes = some rs

def putTape (s : Store) (prior : Array Theorem) : (rs : List Receipt) → Tape s prior rs
  | [] => ⟨s,fun h => h,[],fun _ _ _ => rfl⟩
  | r :: rs =>
    let w := putRequest s r.parents r.witness
    let a := putTheorem w.store r.conclusion
    let n : HOLGraphInference.Node := ⟨w.op,a.id,r.origin⟩
    let tail := putTape a.store (prior.push r.conclusion) rs
    ⟨tail.store,fun h => tail.later (a.later (w.later h)),n :: tail.nodes,by
      intro t f good
      obtain ⟨look,rest⟩ := (show Mettapedia.Logic.DerivationGraph.lookupPremises prior r.parents =
        some r.witness.premises ∧ linked (prior.push r.conclusion) rs = true by simpa [linked] using good)
      have edges := w.edges (Mettapedia.Logic.DerivationGraph.lookupPremises_length prior look).symm
      have out : t.db.theorems[a.id]? = some r.conclusion := f (tail.later a.found)
      have opRead := w.reads t (fun h => f (tail.later (a.later h)))
      have decode : n.read t.arena.target t.db prior = some r := by
        simp [n,Node.read,edges,look,opRead,out]
      simp [projectFrom,decode,tail.projects t f rest]⟩

/-- Raw address data can be exported for any submitted root and theorem.
Use the checked interface below to report contradictory source premises. -/
structure Image where
  syntaxRows : List HOLSyntaxArena.Row
  certificate : HOLGraphInference.Certificate

def emit (claim : Theorem) (cert : ProofSystem.Certificate) : Image :=
  let c := putTheorem Store.empty claim
  let tape := putTape c.store #[] cert.1
  ⟨tape.store.arena.rows,⟨tape.store.tableRows,tape.nodes,cert.2,c.id⟩⟩

theorem emit_roundtrip (claim : Theorem) (cert : ProofSystem.Certificate) (links : linked #[] cert.1 = true) :
    let image := emit claim cert
    projectSource image.syntaxRows image.certificate = some (claim,cert) := by
  let c := putTheorem Store.empty claim
  let t := putTape c.store #[] cert.1
  have found : t.store.db.theorems[c.id]? = some claim := t.later c.found
  have proj := t.projects t.store (fun h => h) links
  change (HOLSyntaxArena.replay t.store.arena.rows).bind (fun atoms =>
    project atoms ⟨t.store.tableRows,t.nodes,cert.2,c.id⟩) = some (claim,cert)
  simp [HOLSyntaxArena.replay,t.store.arena.run,project,t.store.valid,found,proj]

private theorem projected_links (atoms : HOLSyntaxArena.Cache) (db : Tables) (prior : Array Theorem)
    (nodes : List HOLGraphInference.Node) (rs : List Receipt) (ok : projectFrom atoms db prior nodes = some rs) :
    linked prior rs = true := by
  induction nodes generalizing prior rs with
  | nil => cases Option.some.inj ok; rfl
  | cons n ns ih =>
    obtain ⟨r,h,tail,good,same⟩ := (by simpa [projectFrom,Option.bind_eq_some_iff] using ok)
    subst rs
    have lookup := (Node.observations h).2.2.2
    simp [linked,lookup,ih _ _ good]

/-- Every image projecting to a submitted ordinary certificate forces the
complete occurrence list to match the theorem operands of its witness. -/
theorem linked_of_projectSource {img : Image} {claim : Theorem} {cert : ProofSystem.Certificate}
    (ok : projectSource img.syntaxRows img.certificate = some (claim,cert)) : linked #[] cert.1 = true := by
  obtain ⟨atoms,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨db,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rs,rows,done_⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj done_
  exact projected_links atoms db #[] img.certificate.nodes rs rows

theorem emit_roundtrip_iff (claim : Theorem) (cert : ProofSystem.Certificate) :
    let image := emit claim cert
    projectSource image.syntaxRows image.certificate = some (claim,cert) ↔ linked #[] cert.1 = true :=
  ⟨linked_of_projectSource,emit_roundtrip claim cert⟩

/-- A failed submission cannot acquire authority by translation. The
successful branch preserves even a false claimed theorem and invalid root. -/
def export? (claim : Theorem) (cert : ProofSystem.Certificate) : Option Image :=
  if linked #[] cert.1 then some (emit claim cert) else none

theorem export_acceptance (policy : AxiomPolicy) [DecidablePred policy] (claim : Theorem)
    (cert : ProofSystem.Certificate) (links : linked #[] cert.1 = true) :
    let image := emit claim cert
    checkSource policy image.syntaxRows image.certificate = (ProofSystem.checker policy).check claim cert := by
  have h := emit_roundtrip claim cert links
  generalize he : emit claim cert = image at h ⊢
  apply Bool.eq_iff_iff.mpr
  rw [checkSource_iff]
  constructor
  · rintro ⟨th,c,pr,ok⟩
    cases Option.some.inj (h.symm.trans pr)
    exact ok
  · exact fun ok => ⟨claim,cert,h,ok⟩

private theorem links_of_replay (policy : AxiomPolicy) [DecidablePred policy] (prior out : Array Theorem)
    (rs : List Receipt) (ok : Mettapedia.Logic.DerivationGraph.replayFrom (ruleWitness policy) prior rs = some out) :
    linked prior rs = true := by
  induction rs generalizing prior with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨mid,step,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨lookup,_,rfl⟩ := (ProofSystem.node_replay_iff policy ..).mp step
    simp [linked,lookup,ih _ tail]

theorem links_of_accepted (policy : AxiomPolicy) [DecidablePred policy] {claim : Theorem}
    {cert : ProofSystem.Certificate} (ok : (ProofSystem.checker policy).check claim cert = true) :
    linked #[] cert.1 = true := by
  obtain ⟨out,run,_⟩ := (ProofSystem.checker_check_iff policy ..).mp ok
  exact links_of_replay policy #[] out cert.1 run

/-- Composition with the checked exporter reflects refusal even if an input
names a future parent, chooses the wrong operand or has the wrong arity. -/
theorem checked_export_eq (policy : AxiomPolicy) [DecidablePred policy] (claim : Theorem)
    (cert : ProofSystem.Certificate) :
    (export? claim cert).any (fun image => checkSource policy image.syntaxRows image.certificate) =
      (ProofSystem.checker policy).check claim cert := by
  cases h : linked #[] cert.1 with
  | true => simpa [export?,h] using export_acceptance policy claim cert h
  | false =>
    have refuse : (ProofSystem.checker policy).check claim cert = false := by
      cases ok : (ProofSystem.checker policy).check claim cert with
      | false => rfl
      | true =>
        have yes := links_of_accepted policy ok
        simp [h] at yes
    simp [export?,h,refuse]

/-- The first unrepresentable source occurrence. Keep its original requested
operands, the full address list and the actual lookup for diagnosis. -/
structure Mismatch where
  position : Nat
  submitted : Receipt
  resolved : Option (List Theorem)

def firstMismatch (prior : Array Theorem) : List Receipt → Option Mismatch
  | [] => none
  | r :: rs =>
    let got := Mettapedia.Logic.DerivationGraph.lookupPremises prior r.parents
    if got = some r.witness.premises then firstMismatch (prior.push r.conclusion) rs
    else some ⟨prior.size,r,got⟩

theorem firstMismatch_none_iff (prior : Array Theorem) (rs : List Receipt) :
    firstMismatch prior rs = none ↔ linked prior rs = true := by
  induction rs generalizing prior with
  | nil => simp [firstMismatch,linked]
  | cons r rs ih =>
    by_cases h : Mettapedia.Logic.DerivationGraph.lookupPremises prior r.parents = some r.witness.premises
    · simp [firstMismatch,linked,h,ih]
    · simp [firstMismatch,linked,h]

def exportChecked (claim : Theorem) (cert : ProofSystem.Certificate) : Except Mismatch Image :=
  match firstMismatch #[] cert.1 with
  | some bad => .error bad
  | none => .ok (emit claim cert)

theorem exportChecked_toOption (claim : Theorem) (cert : ProofSystem.Certificate) :
    (exportChecked claim cert).toOption = export? claim cert := by
  cases h : firstMismatch #[] cert.1 with
  | none => simp [Except.toOption,exportChecked,h,export?,(firstMismatch_none_iff ..).mp h]
  | some bad =>
    have no : linked #[] cert.1 ≠ true := fun yes => by
      have impossible := (firstMismatch_none_iff ..).mpr yes
      simp [h] at impossible
    simp [Except.toOption,exportChecked,h,export?,no]

/-- For a fixed theory, replay proof occurrences through the live registered
primitive gate, resolving the next operation against the newly issued cache. -/
def runRegistered (policy : AxiomPolicy) [DecidablePred policy] (b : HOLLightTransport.Backend)
    (atoms : HOLSyntaxArena.Cache) (db : Tables) (before : Registered.State) (ns : List HOLGraphInference.Node) :
    Option Registered.State := ns.foldlM (fun st n => stepRegistered policy b atoms db st n) before

/-- Equality of the complete registered result (context, cache, journal), for
any starting state whose existing cache resolves the submitted addresses.
It covers native refusals at any position in the tape. -/
theorem registered_project (policy : AxiomPolicy) [DecidablePred policy] (b : HOLLightTransport.Backend)
    (atoms : HOLSyntaxArena.Cache) (db : Tables) (before : Registered.State)
    (ns : List HOLGraphInference.Node) (rs : List Receipt) (ok : projectFrom atoms db before.cache ns = some rs) :
    runRegistered policy b atoms db before ns =
      HOLLightTransport.replayRegistered policy b before (HOLSharedCertificate.commands before.context (rs,0)) := by
  rw [HOLLightTransport.replayRegistered_eq]
  induction ns generalizing before rs with
  | nil => cases Option.some.inj ok; rfl
  | cons n ns ih =>
    obtain ⟨r,read,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest,projected,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj eq
    let cmd := Registered.Command.proof r (ExportReplay.instanceCertificates before.context.signature)
    have hc : n.command? atoms db before = some cmd := by simp [HOLGraphInference.Node.command?,read,cmd]
    have hs : stepRegistered policy b atoms db before n = Registered.apply policy before cmd := by
      simp [stepRegistered_eq,hc]
    change (stepRegistered policy b atoms db before n >>= fun st => runRegistered policy b atoms db st ns) =
      (Registered.apply policy before cmd >>= fun st =>
        Registered.replayFrom policy st (HOLSharedCertificate.commands before.context (rest,0)))
    cases step : stepRegistered policy b atoms db before n with
    | none => simp [← hs,step]
    | some mid =>
      obtain ⟨v,read',_,_,_,_,_,cx,cache,_⟩ := registered_observations policy b step
      cases Option.some.inj (read.symm.trans read')
      have tailOK := ih mid rest (by simpa [cache] using projected)
      simpa [← hs,step,cx] using tailOK

def replayImage (policy : AxiomPolicy) [DecidablePred policy] (b : HOLLightTransport.Backend)
    (ctx : DefinitionAdapters.TheoryContext) (img : Image) : Option Registered.State := do
  let atoms ← HOLSyntaxArena.replay img.syntaxRows
  let db ← readTables atoms img.certificate.tables
  runRegistered policy b atoms db (Registered.empty ctx) img.certificate.nodes

theorem emit_registered (policy : AxiomPolicy) [DecidablePred policy] (b : HOLLightTransport.Backend)
    (ctx : DefinitionAdapters.TheoryContext) (claim : Theorem) (cert : ProofSystem.Certificate)
    (links : linked #[] cert.1 = true) :
    replayImage policy b ctx (emit claim cert) =
      HOLLightTransport.replayRegistered policy b (Registered.empty ctx) (HOLSharedCertificate.commands ctx cert) := by
  let c := putTheorem Store.empty claim
  let t := putTape c.store #[] cert.1
  have proj := t.projects t.store (fun h => h) links
  have equal := registered_project policy b t.store.arena.target t.store.db (Registered.empty ctx) t.nodes cert.1 proj
  change (do
    let atoms ← HOLSyntaxArena.replay t.store.arena.rows
    let db ← readTables atoms t.store.tableRows
    runRegistered policy b atoms db (Registered.empty ctx) t.nodes) = _
  simpa [HOLSyntaxArena.replay,t.store.arena.run,t.store.valid,HOLSharedCertificate.commands,Registered.empty] using equal

private theorem registered_links (policy : AxiomPolicy) [DecidablePred policy]
    (ctx : DefinitionAdapters.TheoryContext) (before after : Registered.State) (rs : List Receipt)
    (ok : Registered.replayFrom policy before (HOLSharedCertificate.commands ctx (rs,0)) = some after) :
    linked before.cache rs = true := by
  induction rs generalizing before with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨mid,ran,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨output,checked,_,cache,_⟩ := Registered.apply_result policy ran
    obtain ⟨out,step,tail⟩ := Option.bind_eq_some_iff.mp checked
    split at tail
    · cases Option.some.inj tail
      have primitive := (ProofSystem.node_replay_iff policy ..).mp step
      have links := ih mid rest
      simpa [linked,primitive.1] using (show linked (before.cache.push r.conclusion) rs = true by
        simpa [cache] using links)
    · contradiction

/-- All receipts, including malformed ones: the checked export and register
composition equals the original registered run, with its exact refusal. -/
theorem checked_registered_eq (policy : AxiomPolicy) [DecidablePred policy] (b : HOLLightTransport.Backend)
    (ctx : DefinitionAdapters.TheoryContext) (claim : Theorem) (cert : ProofSystem.Certificate) :
    (exportChecked claim cert).toOption.bind (replayImage policy b ctx) =
      HOLLightTransport.replayRegistered policy b (Registered.empty ctx) (HOLSharedCertificate.commands ctx cert) := by
  rw [exportChecked_toOption]
  cases h : linked #[] cert.1 with
  | true => simpa [export?,h] using emit_registered policy b ctx claim cert h
  | false =>
    rw [HOLLightTransport.replayRegistered_eq]
    cases hr : Registered.replayFrom policy (Registered.empty ctx) (HOLSharedCertificate.commands ctx cert) with
    | none => simp [export?,h]
    | some out =>
      have good := registered_links policy ctx (Registered.empty ctx) out cert.1 hr
      simp [Registered.empty,h] at good

/-- Inspect the root and full theorem explicitly submitted by the graph and
compare them with the externally supplied target at the receiving signature. -/
def registeredCheck (policy : AxiomPolicy) [DecidablePred policy] (b : HOLLightTransport.Backend)
    (ctx : DefinitionAdapters.TheoryContext) (expected : Nat) (claim : Theorem) (img : Image) : Bool :=
  ((do
    let atoms ← HOLSyntaxArena.replay img.syntaxRows
    let db ← readTables atoms img.certificate.tables
    let submitted ← db.theorems[img.certificate.claim]?
    return submitted.structuralSame claim && HOLSharedCertificate.rootMatches expected claim img.certificate.root
      (runRegistered policy b atoms db (Registered.empty ctx) img.certificate.nodes)) : Option Bool).getD false

/-- Equality of the actual receiving check on all inputs. The checker reads
both the stated claim and the root from the emitted graph. It includes a
wrong externally expected root or claim, a missing declaration, and a
malformed source with contradictory premise occurrences. -/
theorem registered_triangle (policy : AxiomPolicy) [DecidablePred policy] (b : HOLLightTransport.Backend)
    (ctx : DefinitionAdapters.TheoryContext) (expected : Nat) (submitted claim : Theorem) (cert : ProofSystem.Certificate) :
    (exportChecked submitted cert).toOption.any (registeredCheck policy b ctx expected claim) =
      (submitted.structuralSame claim && HOLSharedCertificate.check policy ctx b expected claim
        (HOLSharedCertificate.encode cert)) := by
  rw [exportChecked_toOption, HOLSharedCertificate.check_triangle, ← HOLLightTransport.replayRegistered_eq policy b]
  cases h : linked #[] cert.1 with
  | false =>
    have eq := checked_registered_eq policy b ctx submitted cert
    rw [exportChecked_toOption] at eq
    simp [export?,h] at eq
    simp [export?,h,← eq,HOLSharedCertificate.rootMatches]
  | true =>
    simp only [export?,h,ite_true,Option.any_some]
    let c := putTheorem Store.empty submitted
    let t := putTape c.store #[] cert.1
    have root : t.store.db.theorems[c.id]? = some submitted := t.later c.found
    have steps := registered_project policy b t.store.arena.target t.store.db (Registered.empty ctx) t.nodes cert.1
      (t.projects t.store (fun x => x) h)
    change ((do
      let atoms ← HOLSyntaxArena.replay t.store.arena.rows
      let db ← readTables atoms t.store.tableRows
      let th ← db.theorems[c.id]?
      return th.structuralSame claim && HOLSharedCertificate.rootMatches expected claim cert.2
        (runRegistered policy b atoms db (Registered.empty ctx) t.nodes)) : Option Bool).getD false = _
    simp [HOLSyntaxArena.replay,t.store.arena.run,t.store.valid,root]
    rw [steps]
    rfl

#print axioms emit_roundtrip_iff
#print axioms checked_export_eq
#print axioms checked_registered_eq
#print axioms registered_triangle

end Mettapedia.Logic.TierZero.Adequacy.HOLGraphCertificateExport

end
