module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseWire
import all Init.Data.Repr
public import Mettapedia.GSLT.Compilation.EvaluationNativeRuleTable
public import Mettapedia.GSLT.Compilation.EvaluationConstructorEqualityWire
import Std.Data.String.ToNat
import all Init.Data.String.Basic

/-! # Exact serialization of the closed-step service

Generated constructor rows use ordinal registers and guest clauses use the
authored names. The reader recovers those registers and every occurrence in
the reads, absence checks and writes. A private query uses the result sort
of its declared constructor.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Wire
open Mettapedia.OSLF.MeTTaIL Syntax GeneralFirstOrderProjection
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Physical (Header Op)
open ConstructorEquality (numbered)
open ConstructorEquality.Wire (signature declarations)
open LanguageDef.ModuleSource.LbnfDecode (items)
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.NativeTable (list)
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.NativeTable (str)
open Mettapedia.GSLT.Compilation.ConstructorEquality.Wire (ordinarySort)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (serviceRelation)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (serviceRegisters)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (ordinalRegister)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (readFact)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (readQuery)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (readCells)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (readTerm)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (fact)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (query)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (terms)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (term)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (cell)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (form)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (sym)

private def Encodes (reg : String → Atom) (p : Pattern) : Prop :=
  ∃ a, term reg p = some a ∧ readTerm a = .ok p

mutual
private theorem encode_term (reg : String → Atom) (p : Pattern) (ordinary : FirstOrder p)
    (registers : ∀ x ∈ freeVars p, readTerm (form "var" [reg x]) = .ok (.fvar x)) : Encodes reg p := by
  cases ordinary with
  | metavariable x => exact ⟨_,rfl,registers x (by simp [freeVars])⟩
  | constructor h xs children =>
    obtain ⟨as,encode,read⟩ := encode_terms reg xs children (fun child inside x captured =>
      registers x (by simpa only [freeVars] using List.mem_flatMap.mpr ⟨child,inside,captured⟩))
    exact ⟨form "ap" [str h,cell as],by simp [term,encode],
      by simp [form,sym,str,readTerm,read,bind,Except.bind,pure,Except.pure]⟩
termination_by sizeOf p

private theorem encode_terms (reg : String → Atom) (ps : List Pattern) (ordinary : ∀ p ∈ ps, FirstOrder p)
    (registers : ∀ p ∈ ps, ∀ x ∈ freeVars p, readTerm (form "var" [reg x]) = .ok (.fvar x)) :
    ∃ as, terms reg ps = some as ∧ readCells (cell as) = .ok ps := by
  cases ps with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons p ps =>
    obtain ⟨x,encoded,parsed⟩ := encode_term reg p (ordinary p List.mem_cons_self) (registers p List.mem_cons_self)
    obtain ⟨xs,encodedTail,parsedTail⟩ := encode_terms reg ps
      (fun child inside => ordinary child (List.mem_cons_of_mem _ inside))
      (fun child inside => registers child (List.mem_cons_of_mem _ inside))
    refine ⟨x :: xs,by simp [terms,encoded,encodedTail],?_⟩
    change readCells (form "cell" [x,cell xs]) = _
    simp [form,sym,readCells,parsed,parsedTail,bind,Except.bind,pure,Except.pure]
termination_by sizeOf ps
end

private theorem named_term {p : Pattern} (ordinary : FirstOrder p) : Encodes str p :=
  encode_term str p ordinary (fun _ _ => rfl)

private theorem ordinal_register (i : Nat) : readTerm (form "var" [ordinalRegister (toString i)]) = .ok (.fvar (toString i)) := by
  change readTerm (form "var" [Atom.grounded (.int (.ofNat (i.repr.toNat?.getD 0)))]) = _
  rw [Nat.toNat?_repr]
  rfl

private theorem arg_term {h : Header} {p : Pattern} (inside : p ∈ h.args) : Encodes ordinalRegister p := by
  obtain ⟨x,present,rfl⟩ := List.mem_map.mp inside
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (show x ∈ numbered "" h.arity from present)
  exact ⟨_,rfl,by simpa using ordinal_register i⟩

private theorem subject_term (h : Header) : Encodes ordinalRegister h.subject := by
  apply encode_term _ _ (.constructor h.label h.args ?_) ?_
  · intro p inside
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp inside
    exact .metavariable x
  · intro x member
    have present : x ∈ h.args.flatMap freeVars := by simpa only [freeVars] using member
    obtain ⟨p,inside,seen⟩ := List.mem_flatMap.mp present
    obtain ⟨y,slot,rfl⟩ := List.mem_map.mp inside
    have same : x = y := by simpa [freeVars] using seen
    subst y
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (show x ∈ numbered "" h.arity from slot)
    simpa using ordinal_register i

protected theorem declaration_inj {l : LanguageDef.Source} (unique : (l.terms.map GrammarRule.label).Nodup)
    {a b : String × (String × List String)} (aa : a ∈ declarations l) (bb : b ∈ declarations l)
    (same : a.1 = b.1) : a = b := by
  obtain ⟨g,source,aRead⟩ := List.mem_filterMap.mp aa
  obtain ⟨h,target,bRead⟩ := List.mem_filterMap.mp bb
  obtain ⟨fs,_,aBuilt⟩ := Option.bind_eq_some_iff.mp aRead
  obtain ⟨ts,_,bBuilt⟩ := Option.bind_eq_some_iff.mp bRead
  obtain rfl : (g.label,g.category,fs) = a := Option.some.inj aBuilt
  obtain rfl : (h.label,h.category,ts) = b := Option.some.inj bBuilt
  have equal : g = h := List.inj_on_of_nodup_map unique source target same
  subst h
  exact Option.some.inj (aRead.symm.trans bRead)
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (declaration_inj)

theorem header_signature {l : LanguageDef.Source} (unique : (l.terms.map GrammarRule.label).Nodup)
    {h : Header} (inside : h ∈ Physical.headers l) :
    ∃ fields, signature l h.label = some (h.sort,fields) ∧ fields.length = h.arity := by
  obtain ⟨⟨label,sort,fs⟩,declared,rfl⟩ := List.mem_map.mp inside
  have found : (declarations l).find? (fun row => row.1 == label) = some (label,sort,fs) := by
    cases pick : (declarations l).find? (fun row => row.1 == label) with
    | none =>
      have no := List.find?_eq_none.mp pick _ declared
      simp at no
    | some row =>
      have label_eq := List.find?_some pick
      change (row.1 == label) = true at label_eq
      exact congrArg some (declaration_inj unique (List.mem_of_find?_eq_some pick) declared (eq_of_beq label_eq))
  exact ⟨fs,by simp [signature,found],rfl⟩

private def QuerySubject (l : LanguageDef.Source) (rel : String) (p : Pattern) : Prop :=
  ∃ h args sort fields, p = .apply h args ∧ signature l h = some (sort,fields) ∧ rel = relationName sort

private theorem query_read {l : LanguageDef.Source} {rel : String} {p : Pattern} {wire : Atom}
    (read : readTerm wire = .ok p) (declared : QuerySubject l rel p) :
    readQuery l (query rel wire) = .ok p := by
  obtain ⟨h,args,sort,fs,rfl,decl,rfl⟩ := declared
  simp [query,form,sym,str,cell,readQuery,readCells,read,decl,bind,Except.bind,pure,Except.pure]

private def EncodableFact (l : LanguageDef.Source) (regs : String → Atom) (rel : String) : Fact → Prop
  | .ask t | .miss t => Encodes regs t ∧ QuerySubject l rel t
  | .need t | .ready t | .closed t | .hit t => Encodes regs t
  | .answer t v => Encodes regs t ∧ Encodes regs v

private theorem encode_fact {l : LanguageDef.Source} {regs : String → Atom} {rel : String} {f : Fact}
    (ok : EncodableFact l regs rel f) : ∃ a, fact regs rel f = some a ∧ readFact l a = .ok f := by
  cases f with
  | ask t =>
    obtain ⟨⟨a,code,read⟩,decl⟩ := ok
    refine ⟨form "demand" [sym "query",query rel a],by simp [fact,code],?_⟩
    simp [form,sym,readFact,query_read read decl,bind,Except.bind,pure,Except.pure]
  | miss t =>
    obtain ⟨⟨a,code,read⟩,decl⟩ := ok
    refine ⟨form "answer" [sym "query",query rel a,cell [a]],by simp [fact,code],?_⟩
    simp [form,sym,readFact,query_read read decl,cell,readCells,read,bind,Except.bind,pure,Except.pure]
  | need t =>
    obtain ⟨a,code,read⟩ := ok
    exact ⟨form "cek-raw-need" [a],by simp [fact,code],by simp [form,sym,readFact,read,bind,Except.bind,pure,Except.pure]⟩
  | ready t =>
    obtain ⟨a,code,read⟩ := ok
    exact ⟨form "cek-raw-ready" [a],by simp [fact,code],by simp [form,sym,readFact,read,bind,Except.bind,pure,Except.pure]⟩
  | closed t =>
    obtain ⟨a,code,read⟩ := ok
    exact ⟨form "cek-raw-closed" [a],by simp [fact,code],by simp [form,sym,readFact,read,bind,Except.bind,pure,Except.pure]⟩
  | hit t =>
    obtain ⟨a,code,read⟩ := ok
    exact ⟨form "cek-raw-hit" [a],by simp [fact,code],by simp [form,sym,readFact,read,bind,Except.bind,pure,Except.pure]⟩
  | answer t v =>
    obtain ⟨⟨a,code,read⟩,⟨b,value,decodeValue⟩⟩ := ok
    exact ⟨form "cek-raw-answer" [a,b],by simp [fact,code,value],
      by simp [form,sym,readFact,read,decodeValue,bind,Except.bind,pure,Except.pure]⟩

private theorem encode_facts (l : LanguageDef.Source) (regs : String → Atom) (rel : String) (fs : List Fact)
    (ok : ∀ f ∈ fs, EncodableFact l regs rel f) :
    ∃ as, fs.mapM (fact regs rel) = some as ∧ as.mapM (readFact l) = .ok fs := by
  induction fs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons f fs ih =>
    obtain ⟨a,code,read⟩ := encode_fact (ok f List.mem_cons_self)
    obtain ⟨as,tail,readTail⟩ := ih (fun g inside => ok g (List.mem_cons_of_mem _ inside))
    exact ⟨a::as,by simp [List.mapM_cons,code,tail],
      by simp [List.mapM_cons,read,readTail,bind,Except.bind,pure,Except.pure]⟩

private theorem items_list (xs : List Atom) : items (list xs) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change items (.expression [.symbol "LCons",x,list xs]) = _
    simp [items,ih,bind,Except.bind,pure,Except.pure]

private theorem schema_body {l : LanguageDef.Source} (op : Op)
    (ok : ∀ f ∈ op.schema.reads ++ op.schema.absent ++ op.schema.makes,
      EncodableFact l (serviceRegisters op) (serviceRelation op) f) :
    ∃ a, body op = some a ∧ ∀ name, decode l ⟨name,a⟩ = .ok op.schema := by
  obtain ⟨rs,reads,readRs⟩ := encode_facts l (serviceRegisters op) (serviceRelation op) op.schema.reads
    (fun f mem => ok f (List.mem_append_left _ (List.mem_append_left _ mem)))
  obtain ⟨ns,absent,readNs⟩ := encode_facts l (serviceRegisters op) (serviceRelation op) op.schema.absent
    (fun f mem => ok f (List.mem_append_left _ (List.mem_append_right _ mem)))
  obtain ⟨ws,makes,readWs⟩ := encode_facts l (serviceRegisters op) (serviceRelation op) op.schema.makes
    (fun f mem => ok f (List.mem_append_right _ mem))
  cases ns with
  | nil =>
    have empty : op.schema.absent = [] := (Except.ok.inj readNs).symm
    refine ⟨list [form "read" rs,form "make" ws],by simp [body,reads,absent,makes],?_⟩
    intro name
    simp [decode,items_list,form,sym,readRs,readWs,bind,Except.bind,pure,Except.pure]
    rw [←empty]
  | cons a rest =>
    refine ⟨list [form "read" rs,form "absent" (a::rest),form "make" ws],by simp [body,reads,absent,makes],?_⟩
    intro name
    simp [decode,items_list,form,sym,readRs,readNs,readWs,bind,Except.bind,pure,Except.pure]

private theorem schema_encodes {l : LanguageDef.Source} (op : Op)
    (guards : ∀ h, op = .request h ∨ op = .miss h → ∃ fields, signature l h.label = some (h.sort,fields)) :
    ∀ f ∈ op.schema.reads ++ op.schema.absent ++ op.schema.makes,
      EncodableFact l (serviceRegisters op) (serviceRelation op) f := by
  cases op with
  | request h =>
    obtain ⟨fields,decl⟩ := guards h (Or.inl rfl)
    have typed : QuerySubject l (relationName h.sort) h.subject := ⟨h.label,h.args,h.sort,fields,rfl,decl,rfl⟩
    intro f included
    simp [Op.schema] at included
    rcases included with rfl | rfl
    · exact ⟨subject_term h,typed⟩
    · exact subject_term h
  | miss h =>
    obtain ⟨fields,decl⟩ := guards h (Or.inr rfl)
    have typed : QuerySubject l (relationName h.sort) h.subject := ⟨h.label,h.args,h.sort,fields,rfl,decl,rfl⟩
    intro f included
    simp [Op.schema] at included
    rcases included with rfl | rfl | rfl | rfl
    · exact ⟨subject_term h,typed⟩
    · exact subject_term h
    · exact subject_term h
    · exact ⟨subject_term h,typed⟩
  | expand h =>
    intro f included
    simp only [Op.schema,List.append_nil,List.cons_append,List.nil_append,List.mem_cons] at included
    rcases included with rfl | inside
    · exact subject_term h
    · obtain ⟨p,mem,rfl⟩ := List.mem_map.mp inside
      exact arg_term mem
  | ready h =>
    intro f included
    simp only [Op.schema,List.append_nil,List.cons_append,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at included
    rcases included with rfl | inside | rfl
    · exact subject_term h
    · obtain ⟨p,mem,rfl⟩ := List.mem_map.mp inside
      exact arg_term mem
    · exact subject_term h
  | close =>
    intro f included
    simp [Op.schema] at included
    have zero : Encodes ordinalRegister (.fvar "0") := by
      refine ⟨form "var" [ordinalRegister "0"],rfl,?_⟩
      simpa only [show toString (0 : Nat) = "0" by decide] using ordinal_register 0
    rcases included with rfl | rfl <;> exact zero
  | clause a =>
    intro f included
    simp only [Op.schema,List.append_nil,List.cons_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at included
    rcases included with rfl | inside | rfl | rfl
    · exact named_term a.firstOrder
    · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp inside
      exact ⟨named_term (.metavariable q.input),named_term (a.targets q mem)⟩
    · exact ⟨named_term a.firstOrder,named_term a.resultFO⟩
    · exact named_term a.firstOrder

/-- Every generated service body is representable and the actual decoder
returns the source schema, including the ordered occurrence lists. The
private rule label does not enter the schema. -/
theorem body_decodes {l : LanguageDef.Source} (op : Op)
    (guards : ∀ h, op = .request h ∨ op = .miss h → ∃ fields, signature l h.label = some (h.sort,fields)) :
    ∃ a, body op = some a ∧ ∀ name, decode l ⟨name,a⟩ = .ok op.schema :=
  schema_body op (schema_encodes op guards)

end Mettapedia.GSLT.Compilation.ClosedPremises.Wire
