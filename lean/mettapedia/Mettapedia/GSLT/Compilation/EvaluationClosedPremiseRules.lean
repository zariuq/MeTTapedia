module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseRounds
public import Mettapedia.GSLT.Compilation.EvaluationNonlinearPatternCoverage

/-! # The finite physical rules of a closed step table

All schemas have the same instantiation semantics. The complete set of
makes of every enabled instance is added to the entry snapshot. Indexed
registers in the constructor schemas range independently at every arity.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Physical
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ConstructorEquality (numbered numbered_distinct)

def Fact.fill (b : Bindings) : ClosedPremises.Fact → ClosedPremises.Fact
  | .ask t => .ask (applyBindings b t)
  | .need t => .need (applyBindings b t)
  | .ready t => .ready (applyBindings b t)
  | .closed t => .closed (applyBindings b t)
  | .hit t => .hit (applyBindings b t)
  | .miss t => .miss (applyBindings b t)
  | .answer t v => .answer (applyBindings b t) (applyBindings b v)

structure Schema where
  reads : List ClosedPremises.Fact
  absent : List ClosedPremises.Fact
  makes : List ClosedPremises.Fact
  deriving DecidableEq, Repr

def Schema.Fires (r : Schema) (w : Store) (f : ClosedPremises.Fact) :=
  ∃ b : Bindings, (∀ a ∈ r.reads, w (Fact.fill b a)) ∧ (∀ a ∈ r.absent, ¬w (Fact.fill b a)) ∧ f ∈ r.makes.map (Fact.fill b)

structure Header where
  label : String
  sort : String
  arity : Nat
  deriving DecidableEq, Repr

def headers (l : LanguageDef.Source) := (ConstructorEquality.Wire.declarations l).map fun (h,s,ss) => Header.mk h s ss.length

theorem header_known {l h n} : Constructor l h n ↔ ∃ header ∈ headers l, header.label = h ∧ header.arity = n := by
  constructor
  · rintro ⟨s,ss,decl,rfl⟩; exact ⟨_,List.mem_map_of_mem decl,rfl,rfl⟩
  · rintro ⟨header,m,hh,hn⟩
    obtain ⟨⟨label,sort,fs⟩,decl,rfl⟩ := List.mem_map.mp m
    cases hh; exact ⟨_,_,decl,hn⟩

def Header.args (h : Header) := (numbered "" h.arity).map Pattern.fvar
def Header.subject (h : Header) := Pattern.apply h.label h.args

theorem Header.realize (h : Header) (xs : List Pattern) (len : xs.length = h.arity) :
    ∃ b : Bindings, h.args.map (applyBindings b) = xs := by
  let ns := numbered "" h.arity
  have length : ns.length = xs.length := by simp [ns,numbered,len]
  obtain ⟨b,_,nd,_,all_⟩ := LinearMatch.matchArgs_fvars ns xs (numbered_distinct "" _) length
  exact ⟨b,LinearMatch.applyBindings_fvars b nd ns xs length all_⟩

def Header.accepts (h : Header) : Pattern → Prop
  | .apply c xs => c = h.label ∧ xs.length = h.arity
  | _ => False

inductive Op where
  | request (h : Header)
  | miss (h : Header)
  | expand (h : Header)
  | ready (h : Header)
  | close
  | clause (a : Arm)

def Op.schema : Op → Schema
  | .request h => ⟨[.ask h.subject],[],[.need h.subject]⟩
  | .miss h => ⟨[.ask h.subject,.closed h.subject],[.hit h.subject],[.miss h.subject]⟩
  | .expand h => ⟨[.need h.subject],[],h.args.map ClosedPremises.Fact.need⟩
  | .ready h => ⟨.need h.subject :: h.args.map ClosedPremises.Fact.closed,[],[.ready h.subject]⟩
  | .close => ⟨[.ready (.fvar "0")],[],[.closed (.fvar "0")]⟩
  | .clause a => ⟨.ready a.rule.left :: a.qs.map (fun q => .answer (.fvar q.input) q.target),[],
      [.answer a.rule.left a.rule.right,.hit a.rule.left]⟩

def ops {l} (p : Program l) (links : List Header) : List Op :=
  links.flatMap (fun h => [.request h,.miss h]) ++ [.close] ++
    (headers l).flatMap (fun h => (if h.arity = 0 then [] else [.expand h]) ++ [.ready h]) ++ p.arms.map .clause

def Emits {l} (p : Program l) (links : List Header) (w : Store) (f : ClosedPremises.Fact) :=
  ∃ op ∈ ops p links, op.schema.Fires w f

def Scoped (links : List Header) (w : Store) := ∀ t, w (.ask t) → ∃ h ∈ links, h.accepts t

private theorem subject_fill (h : Header) (b : Bindings) :
    applyBindings b h.subject = .apply h.label (h.args.map (applyBindings b)) := by rw [Header.subject,applyBindings.eq_def]

private theorem subject_len (h : Header) (b : Bindings) : (h.args.map (applyBindings b)).length = h.arity := by
  simp [Header.args,numbered]

private theorem request_spec (h : Header) (w : Store) (f : ClosedPremises.Fact) :
    (Op.request h).schema.Fires w f ↔ ∃ t, h.accepts t ∧ w (.ask t) ∧ f = .need t := by
  simp only [Schema.Fires,Op.schema,List.mem_singleton,forall_eq,List.not_mem_nil,false_implies,implies_true,
    List.map_cons,List.map_nil,true_and,Fact.fill,subject_fill]
  constructor
  · rintro ⟨b,at_,match_⟩; exact ⟨.apply h.label (h.args.map (applyBindings b)),⟨rfl,subject_len h b⟩,at_,match_⟩
  · rintro ⟨t,match_,at_,rfl⟩
    cases t <;> try contradiction
    obtain ⟨rfl,len⟩ := match_
    obtain ⟨b,eq⟩ := h.realize _ len
    exact ⟨b,by simpa [eq] using at_,by simp [eq]⟩

private theorem miss_spec (h : Header) (w : Store) (f : ClosedPremises.Fact) :
    (Op.miss h).schema.Fires w f ↔
      ∃ t, h.accepts t ∧ w (.ask t) ∧ w (.closed t) ∧ ¬w (.hit t) ∧ f = .miss t := by
  simp [Schema.Fires,Op.schema,Fact.fill,subject_fill]
  constructor
  · rintro ⟨b,⟨asked,closed⟩,absent,made⟩; exact ⟨.apply h.label (h.args.map (applyBindings b)),⟨rfl,subject_len h b⟩,asked,closed,absent,made⟩
  · rintro ⟨t,match_,asked,closed,absent,rfl⟩
    cases t <;> try contradiction
    obtain ⟨rfl,len⟩ := match_
    obtain ⟨b,eq⟩ := h.realize _ len
    exact ⟨b,by simpa [eq] using And.intro asked closed,by simpa [eq] using absent,by simp [eq]⟩

private theorem expand_spec (h : Header) (w : Store) (f : ClosedPremises.Fact) :
    (Op.expand h).schema.Fires w f ↔ ∃ xs : List Pattern, xs.length = h.arity ∧ w (.need (.apply h.label xs)) ∧
      ∃ x ∈ xs, f = .need x := by
  simp [Schema.Fires,Op.schema,subject_fill,Fact.fill,List.map_map,Function.comp_def]
  constructor
  · rintro ⟨b,needed,x,member,made⟩
    exact ⟨_,subject_len h b,needed,_,List.mem_map_of_mem member,made.symm⟩
  · rintro ⟨xs,len,need,x,member,rfl⟩
    obtain ⟨b,eq⟩ := h.realize xs len
    obtain ⟨u,used,same⟩ := List.mem_map.mp (eq ▸ member)
    exact ⟨b,by simpa [eq] using need,u,used,by simp [same]⟩

private theorem ready_spec (h : Header) (w : Store) (f : ClosedPremises.Fact) :
    (Op.ready h).schema.Fires w f ↔ ∃ xs : List Pattern, xs.length = h.arity ∧ w (.need (.apply h.label xs)) ∧
      (∀ x ∈ xs, w (.closed x)) ∧ f = .ready (.apply h.label xs) := by
  simp [Schema.Fires,Op.schema,subject_fill,Fact.fill]
  constructor
  · rintro ⟨b,⟨need,all_⟩,made⟩
    refine ⟨_,subject_len h b,need,?_,made⟩
    rintro x member; obtain ⟨u,used,rfl⟩ := List.mem_map.mp member; exact all_ u used
  · rintro ⟨xs,len,need,closed,rfl⟩
    obtain ⟨b,eq⟩ := h.realize xs len
    exact ⟨b,⟨by simpa [eq] using need,fun u m => closed _ (eq ▸ List.mem_map_of_mem m)⟩,by simp [eq]⟩

private theorem close_spec (w : Store) (f : ClosedPremises.Fact) :
    Op.close.schema.Fires w f ↔ ∃ t, w (.ready t) ∧ f = .closed t := by
  simp [Schema.Fires,Op.schema,Fact.fill]
  constructor
  · rintro ⟨b,yes,eq⟩; exact ⟨_,yes,eq⟩
  · rintro ⟨t,yes,rfl⟩
    exact ⟨[("0",t)],by simpa [applyBindings.eq_def] using yes,by simp [applyBindings.eq_def]⟩

private theorem clause_spec (a : Arm) (w : Store) (f : ClosedPremises.Fact) :
    (Op.clause a).schema.Fires w f ↔ ∃ t v, w (.ready t) ∧ a.fires (answers w) t v ∧ (f = .answer t v ∨ f = .hit t) := by
  simp only [Schema.Fires,Op.schema,List.mem_cons,List.mem_map,or_false,forall_eq_or_imp,List.not_mem_nil,
    false_implies,implies_true,true_and,List.map_cons,List.map_nil,Fact.fill]
  constructor
  · rintro ⟨b,⟨ready,children⟩,made⟩
    exact ⟨_,_,ready,⟨b,rfl,fun q h => children _ ⟨q,h,rfl⟩,rfl⟩,made⟩
  · rintro ⟨_,_,ready,⟨b,rfl,children,rfl⟩,made⟩
    refine ⟨b,⟨ready,?_⟩,made⟩
    rintro _ ⟨q,h,rfl⟩; exact children q h

private theorem op_mem {l} (p : Program l) (links : List Header) (op : Op) :
    op ∈ ops p links ↔ match op with
    | .request h | .miss h => h ∈ links
    | .expand h => h ∈ headers l ∧ h.arity ≠ 0
    | .ready h => h ∈ headers l
    | .close => True
    | .clause a => a ∈ p.arms := by
  have optional (h : Header) (x : Op) : x ∈ (if h.arity = 0 then [] else [Op.expand h]) ↔ h.arity ≠ 0 ∧ x = .expand h := by
    by_cases zero : h.arity = 0 <;> simp [zero]
  cases op <;> simp [ops,List.mem_flatMap,List.mem_map,optional]

theorem emits_iff {l} (p : Program l) (links : List Header) (w : Store) (scope : Scoped links w) (f : ClosedPremises.Fact) :
    Emits p links w f ↔ Produces p w f := by
  constructor
  · rintro ⟨op,mem,fires⟩
    have allowed := (op_mem p links op).mp mem
    cases op with
    | request h => obtain ⟨t,_,used,rfl⟩ := (request_spec ..).mp fires; exact .request used
    | miss h => obtain ⟨t,_,ask,closed,absent,rfl⟩ := (miss_spec ..).mp fires; exact .miss ask closed absent
    | expand h =>
      obtain ⟨xs,len,need,x,member,rfl⟩ := (expand_spec ..).mp fires
      exact .expand (header_known.mpr ⟨h,allowed.1,rfl,len.symm⟩) need member
    | ready h =>
      obtain ⟨xs,len,need,kids,rfl⟩ := (ready_spec ..).mp fires
      exact .prepare (header_known.mpr ⟨h,allowed,rfl,len.symm⟩) need kids
    | close => obtain ⟨_,ready,rfl⟩ := (close_spec ..).mp fires; exact .close ready
    | clause a =>
      obtain ⟨t,v,ready,der,rfl | rfl⟩ := (clause_spec ..).mp fires
      · exact .answer ready ⟨a,allowed,der⟩
      · exact .hit ready ⟨a,allowed,der⟩
  · intro step_; cases step_ with
    | request asked =>
      obtain ⟨h,member,match_⟩ := scope _ asked
      exact ⟨_,(op_mem p links (.request h)).mpr member,(request_spec ..).mpr ⟨_,match_,asked,rfl⟩⟩
    | miss asked closed absent =>
      obtain ⟨h,member,match_⟩ := scope _ asked
      exact ⟨_,(op_mem p links (.miss h)).mpr member,(miss_spec ..).mpr ⟨_,match_,asked,closed,absent,rfl⟩⟩
    | @expand h xs x legal need member =>
      obtain ⟨g,found,label,len⟩ := header_known.mp legal
      have positive := List.length_pos_of_mem member
      exact ⟨_,(op_mem p links (.expand g)).mpr ⟨found,by omega⟩,
        (expand_spec ..).mpr ⟨xs,len.symm,label ▸ need,x,member,rfl⟩⟩
    | @prepare h xs legal need children =>
      obtain ⟨g,found,label,len⟩ := header_known.mp legal
      exact ⟨_,(op_mem p links (.ready g)).mpr found,(ready_spec ..).mpr ⟨xs,len.symm,label ▸ need,children,by rw [label]⟩⟩
    | close ready => exact ⟨_,(op_mem p links .close).mpr trivial,(close_spec ..).mpr ⟨_,ready,rfl⟩⟩
    | answer ready der =>
      obtain ⟨a,found,yes⟩ := der
      exact ⟨_,(op_mem p links (.clause a)).mpr found,(clause_spec ..).mpr ⟨_,_,ready,yes,.inl rfl⟩⟩
    | hit ready der =>
      obtain ⟨a,found,yes⟩ := der
      exact ⟨_,(op_mem p links (.clause a)).mpr found,(clause_spec ..).mpr ⟨_,_,ready,yes,.inr rfl⟩⟩

def snapshots {l} (p : Program l) (links : List Header) (arrivals : Nat → Pattern → Prop) : Nat → Store
  | 0 => issued arrivals 0
  | n+1 => fun f => snapshots p links arrivals n f ∨ issued arrivals (n+1) f ∨ Emits p links (snapshots p links arrivals n) f

private theorem asked_before {l} (p : Program l) (arrivals : Nat → Pattern → Prop) {n t} (ask : run p arrivals n (.ask t)) :
    ∃ k, k ≤ n ∧ arrivals k t := by
  induction n with
  | zero => exact ⟨0,by omega,ask⟩
  | succ n ih =>
    rcases ask with old | new_ | derived
    · obtain ⟨k,le,at_⟩ := ih old; exact ⟨k,by omega,at_⟩
    · exact ⟨_,Nat.le_refl _,new_⟩
    · cases derived

theorem snapshots_eq {l} (p : Program l) (links : List Header) (arrivals : Nat → Pattern → Prop)
    (allowed : ∀ n t, arrivals n t → ∃ h ∈ links, h.accepts t) (n : Nat) :
    snapshots p links arrivals n = run p arrivals n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext f; apply propext
    have inScope : Scoped links (run p arrivals n) := by
      intro t asked
      obtain ⟨k,_,at_⟩ := asked_before p arrivals asked
      exact allowed k t at_
    simp only [snapshots,run,round,ih,emits_iff p links _ inScope]

theorem snapshot_miss_iff {l} (p : Program l) (links : List Header) (arrivals : Nat → Pattern → Prop)
    (allowed : ∀ n t, arrivals n t → ∃ h ∈ links, h.accepts t) (rel : Engine.RelationEnv) (t : Pattern) {sort}
    (typed : ConstructorEquality.Object (ConstructorEquality.Wire.signature l) sort t)
    (n : Nat) (asked : snapshots p links arrivals n (.ask t)) :
    snapshots p links arrivals (n + 3 * LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration.sourceHeight t + 2) (.miss t) ↔
      ¬∃ v, Step rel l t v := by
  rw [snapshots_eq p links arrivals allowed] at asked ⊢
  exact miss_iff p arrivals rel t typed n asked

/-- Execute all writes of one chosen rule instance against the entry store.
A serial scheduler may select this instance while another enabled positive
rule is still waiting. -/
def Schema.fireOne (r : Schema) (b : Bindings) (store : List ClosedPremises.Fact) : Option (List ClosedPremises.Fact) :=
  if (r.reads.map (Fact.fill b)).all store.contains && (r.absent.map (Fact.fill b)).all (fun f => !store.contains f) then
    some ((store ++ r.makes.map (Fact.fill b)).eraseDups)
  else none

theorem Schema.fireOne_spec (r : Schema) (b : Bindings) (store : List ClosedPremises.Fact) {next}
    (fired : r.fireOne b store = some next) :
    (∀ a ∈ r.reads, Fact.fill b a ∈ store) ∧ (∀ a ∈ r.absent, Fact.fill b a ∉ store) ∧
      ∀ a, a ∈ next ↔ a ∈ store ∨ a ∈ r.makes.map (Fact.fill b) := by
  unfold fireOne at fired
  split at fired
  next ok =>
    cases fired
    simpa [List.all_eq_true] using ok
  next => contradiction

/-- Under serial firing, closing a ready question and then testing absence
can precede publication of its positive answer. This schedule starts from
an explicitly requested, ready question and uses two genuine schema fires. -/
theorem serial_close_race {l} (p : Program l) (links : List Header) (h : Header) (listed : h ∈ links)
    (t : Pattern) (selected : h.accepts t) :
    let before : Store := fun f => f = .ask t ∨ f = .ready t
    let premature : Store := fun f => before f ∨ f = .closed t
    Emits p links before (.closed t) ∧ Emits p links premature (.miss t) := by
  intro before premature
  exact ⟨⟨_,(op_mem p links .close).mpr trivial,(close_spec ..).mpr ⟨t,.inr rfl,rfl⟩⟩,
    ⟨_,(op_mem p links (.miss h)).mpr listed,(miss_spec ..).mpr ⟨t,selected,.inl (.inl rfl),.inr rfl,by simp [premature,before],rfl⟩⟩⟩


end Mettapedia.GSLT.Compilation.ClosedPremises.Physical
