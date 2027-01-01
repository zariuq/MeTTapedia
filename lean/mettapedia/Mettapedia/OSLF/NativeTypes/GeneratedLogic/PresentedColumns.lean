module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.BagJudgmentPremises
public import Mettapedia.OSLF.MeTTaIL.NewReplies
public import Mettapedia.OSLF.MeTTaIL.DeclaredMatching

/-!
# Reading a relation modulo collection laws

The caller supplies some columns and recovers the others from a chosen
presentation. An echoed column can be permuted. A constant output has a
single presentation. In either case, a successful comparison of a bound
column survives taking representatives. Unassigned columns can still
supply any available value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.PresentedColumns

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open CanonicalBags (Same canon canon_idempotent)
open RootQueries (ask field fields)

/-- The domain of the caller's assignment. -/
def Named (bs : Bindings) (keys : List String) : Prop :=
  ∀ x, (bs.lookup x).isSome ↔ x ∈ keys

variable {a b c : Bindings} {keys xs : List String}

theorem Named.self (bs : Bindings) : Named bs (bs.map Prod.fst) := by
  intro x
  simp [Bindings.lookup,List.find?_isSome]

theorem Named.congr (known : Named a keys) (same : ∀ x, x ∈ keys ↔ x ∈ xs) :
    Named a xs := fun x => (known x).trans (same x)

theorem Named.canon (h : Named a keys) : Named (BagForms.canonBindings a) keys := by
  intro x
  rw [BagForms.lookup_canonBindings,Option.isSome_map,h]

theorem Named.member (h : Named a keys) (x : String) (v : Pattern) :
    Named (bindParameter a x v) (x :: keys) := by
  intro y
  rw [List.mem_cons,← h]
  by_cases same : y = x <;> simp [Bindings.lookup,find?_bindParameter,same]

theorem merge_names {eq : Pattern → Pattern → Bool} (join : mergeBindingsWith eq a b = some c)
    (x : String) :
    (c.lookup x).isSome ↔ (a.lookup x).isSome ∨ (b.lookup x).isSome := by
  rw [DeclaredInstantiation.lookup_of_mergeBindingsWith_eq_some join]
  cases a.lookup x <;> simp

theorem Named.merge (prior : Named a keys) (more : Named b xs)
    (join : mergeBindings a b = some c) : Named c (keys ++ xs) := by
  intro x
  rw [List.mem_append,← prior,← more]
  exact merge_names (eq := (· == ·)) join x

theorem Named.filled {s : Pattern} (known : Named a keys) (used : s.freeFvarNames ⊆ keys) :
    Inputs.missing a s = [] := by
  have none : s.freeFvarNames.filter (fun x => (a.lookup x).isNone) = [] :=
    List.filter_eq_nil_iff.mpr fun x m => by
      obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ((known x).mpr (used m))
      simp [hit]
  rw [Inputs.missing,none]
  rfl

theorem Named.fresh {p : Pattern} (known : Named a keys) (disjoint : ∀ x ∈ p.freeFvarNames, x ∉ keys) :
    NewReplies.Unbound a p := by
  intro x m
  cases h : a.lookup x with
  | none => rfl
  | some _ => exact False.elim (disjoint x m ((known x).mp (Option.isSome_iff_exists.mpr ⟨_,h⟩)))

theorem Named.of_match {p t : Pattern} (linear : p.freeFvarNames.Nodup) (hit : a ∈ matchPattern p t) :
    Named a p.freeFvarNames := by
  rw [← matchPatternReading_identity [] 0] at hit
  have eq := (LinearReading.term Frame.agrees (· == ·) identityReading [] 0 p t linear).keys a hit
  exact (Named.self a).congr fun _ => eq.mem_iff

/-- Only the comparisons which can fire need to be stable. -/
def Aligned (input offered : Pattern) : Prop :=
  ∀ shown, Same offered shown → Frame.agrees shown input → Same shown input

theorem Aligned.copy {x y : Pattern} (kept : Same x y) : Aligned x y :=
  fun _ matchValue _ => (kept.trans matchValue).symm

theorem Aligned.atom (p : Pattern) (name : String) : Aligned p (.apply name []) := by
  intro v same compared
  have fixed : v = .apply name [] := by
    cases v <;> simp [Same,CanonicalBags.canon_apply,CanonicalBags.canon_collection,canon] at same ⊢
    exact ⟨same.1.symm,same.2⟩
  subst v
  have eq : p = .apply name [] := by
    cases p <;> simp [Frame.agrees,Pattern.eraseBinderMetadata] at compared ⊢
    exact ⟨compared.1.symm,compared.2⟩
  rw [eq]
  rfl

/-- The provider may depend on all arguments. Only the positions in the
response which have counterparts in the request are inspected. -/
def Serves (env : RelationEnv) : Prop :=
  ∀ n ps ts, ts ∈ env.tuples n ps → ∀ u v, (u,v) ∈ ps.zip ts → Aligned u v

theorem Serves.empty : Serves RelationEnv.empty := fun _ _ _ m => by cases m

theorem Serves.echo {env : RelationEnv} (echo : ∀ n ps ts, ts ∈ env.tuples n ps → ts = ps) :
    Serves env := by
  intro n ps ts hit
  rw [echo n ps ts hit]
  clear hit
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro u v m
    rcases List.mem_cons.mp m with eq | later
    · cases eq; exact Aligned.copy rfl
    · exact ih u v later

/-- Taking representatives preserves the comparisons required by the
actual presentation of a tuple. -/
def Compatible (args shown : List Pattern) : Prop :=
  ∀ x y, (x,y) ∈ args.zip shown → Frame.agrees y x → Same y x

theorem compatible {args ts shown : List Pattern}
    (admitted : ∀ x y, (x,y) ∈ args.zip ts → Aligned x y)
    (view : List.Forall₂ Same ts shown) : Compatible args shown := by
  induction view generalizing args with
  | nil => simp [Compatible]
  | cons h _ ih =>
    cases args with
    | nil => simp [Compatible]
    | cons x xs =>
      intro u v m
      rcases List.mem_cons.mp m with eq | later
      · cases eq; exact admitted _ _ List.mem_cons_self _ h
      · exact ih (fun _ _ z => admitted _ _ (List.mem_cons_of_mem _ z)) _ _ later

private theorem slot {x : String} {v : Pattern}
    (agree : Frame.agrees v (applyBindings a (.fvar x)) → Same v (applyBindings a (.fvar x)))
    (hit : b ∈ field .schematic a x v) :
    BagForms.canonBindings b ∈ field .schematic (BagForms.canonBindings a) x (canon v) ∧
    (∀ entry ∈ b, entry.2 = v) ∧
    (∀ z, ((a.lookup z).isSome ∨ (b.lookup z).isSome) ↔ ((a.lookup z).isSome ∨ z = x)) := by
  rw [field] at hit ⊢
  rw [BagForms.lookup_canonBindings]
  cases h : a.lookup x with
  | none =>
    rw [h] at hit
    cases List.mem_singleton.mp hit
    refine ⟨List.mem_singleton_self _,by simp,?_⟩
    intro z
    by_cases hz : x = z <;> simp [Bindings.lookup,hz,Ne.symm]
  | some t =>
    simp only [h] at hit
    split at hit <;> try contradiction
    rename_i yes
    cases List.mem_singleton.mp hit
    rw [BagForms.applyBindings_var,h,Option.getD_some] at agree
    have same : canon v = canon t := agree yes
    refine ⟨by simp [Inputs.equality,Frame.agrees,same,BagForms.canonBindings],by simp,?_⟩
    intro z
    by_cases hz : z = x
    · simp [hz,h]
    · simp [hz,Bindings.lookup]

private theorem uniform {x : String} {v : Pattern} {first middle : Bindings}
    (fresh : x ∉ xs) (answer : first ∈ field .schematic a x v)
    (joined : mergeBindings a first = some middle) :
    ask middle xs = ask a xs := by
  rw [field] at answer
  cases h : a.lookup x with
  | none =>
    rw [h] at answer
    cases List.mem_singleton.mp answer
    simp only [Bindings.lookup,Option.map_eq_none_iff] at h
    simp [mergeBindings,h] at joined
    subst middle
    exact RootQueries.supplies fresh v a
  | some _ =>
    simp only [h] at answer
    split at answer <;> try contradiction
    cases List.mem_singleton.mp answer
    cases (Option.some.inj joined : a = middle)
    rfl

theorem fields_canon {ts : List Pattern} (linear : xs.Nodup)
    (aligned : Compatible (ask a xs) ts) (hit : b ∈ fields .schematic a xs ts) :
    BagForms.canonBindings b ∈ fields .schematic (BagForms.canonBindings a) xs (ts.map canon) ∧
    (∀ entry ∈ b, entry.2 ∈ ts) ∧
    (∀ z, ((a.lookup z).isSome ∨ (b.lookup z).isSome) ↔ ((a.lookup z).isSome ∨ z ∈ xs)) := by
  induction xs generalizing ts a b with
  | nil =>
    cases ts with
    | cons => simp [fields] at hit
    | nil =>
      simp only [fields,List.mem_singleton] at hit
      subst b
      simp [fields,BagForms.canonBindings,Bindings.lookup]
  | cons x xs ih =>
    cases ts with
    | nil => simp [fields] at hit
    | cons t ts =>
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp linear
      rw [fields,List.mem_flatMap] at hit
      obtain ⟨head,m,more⟩ := hit
      cases joined : mergeBindings a head with
      | none => rw [joined] at more; cases more
      | some mid =>
        rw [joined] at more
        obtain ⟨tail,n,out⟩ := List.mem_filterMap.mp more
        obtain ⟨one,oneValue,key⟩ := slot (aligned _ _ List.mem_cons_self) m
        have rest : Compatible (ask mid xs) ts := by
          rw [uniform fresh m joined]
          exact fun u v z => aligned u v (List.mem_cons_of_mem _ z)
        obtain ⟨answers,values,names⟩ := ih nd rest n
        refine ⟨?_,?_,?_⟩
        · rw [List.map_cons,fields,List.mem_flatMap]
          refine ⟨_,one,?_⟩
          rw [BagForms.mergeBindings_canon head joined]
          exact List.mem_filterMap.mpr ⟨_,answers,BagForms.mergeBindings_canon tail out⟩
        · intro entry inside
          rcases BagForms.mem_of_mergeBindings _ out entry inside with start | later
          · exact List.mem_cons.mpr (.inl (oneValue entry start))
          · exact List.mem_cons_of_mem _ (values entry later)
        · intro z
          have j := merge_names (eq := (· == ·)) joined z
          have k := merge_names (eq := (· == ·)) out z
          rw [k,← or_assoc,← j,names,j,key,List.mem_cons,or_assoc]

variable {f : Frame} {n : String} {ps : List Pattern} {l : LanguageDef.Source} {env : RelationEnv}

theorem ask_at (ok : QueryColumns.check f n ps) (bs : Bindings) :
    Guard.provided (some f) env l bs n ps =
      builtinRelationTuples l n (ps.map (applyBindings bs)) ++ env.tuples n (ps.map (applyBindings bs)) := by
  simp only [QueryColumns.check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨depth,columns⟩,ready⟩,_⟩ := ok
  obtain ⟨names,rfl,_⟩ := RootQueries.columns columns
  rw [RootQueries.free_fields] at ready
  rw [Guard.provided,Guard.offer,QueryColumns.offer depth ready]

theorem answer_at (ok : QueryColumns.check f n ps) (service : Serves env)
    {tuple shown : List Pattern}
    (given : tuple ∈ Guard.provided (some f) env l a n ps)
    (view : List.Forall₂ Same tuple shown)
    (hit : b ∈ Guard.accept (some f) a ps shown)
    (joined : mergeBindings a b = some c) (known : Named a keys) :
    BagForms.canonBindings b ∈ Guard.accept (some f) (BagForms.canonBindings a) ps (shown.map canon) ∧
    (∀ entry ∈ b, entry.2 ∈ shown) ∧ Named c (keys ++ Pattern.freeFvarNamesList ps) := by
  rw [ask_at ok] at given
  simp only [QueryColumns.check,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,List.isEmpty_iff,bne_iff_ne] at ok
  obtain ⟨⟨⟨depth,columns⟩,ready⟩,usable⟩ := ok
  obtain ⟨names,rfl,nd⟩ := RootQueries.columns columns
  rw [RootQueries.free_fields] at ready ⊢
  have builtin : builtinRelationTuples l n (ask a names) = [] := by
    rcases usable with empty | ne
    · simp [ask,empty,builtinRelationTuples]
    · rw [builtinRelationTuples]
      intro _ _ equal _
      exact ne equal
  change tuple ∈ builtinRelationTuples l n (ask a names) ++ env.tuples n (ask a names) at given
  rw [builtin,List.nil_append] at given
  have aligned := compatible (service n _ _ given) view
  simp only [Guard.accept,QueryColumns.accept depth ready] at hit ⊢
  obtain ⟨found,values,assigned⟩ := fields_canon nd aligned hit
  refine ⟨found,values,?_⟩
  intro z
  exact (merge_names (eq := (· == ·)) joined z).trans ((assigned z).trans (by rw [known,List.mem_append]))

/-- Variables bound by a positive premise, in the order of its return
positions. A quantified premise keeps its local bindings private. -/
def introduced : Premise → List String
  | .relationQuery _ ps => Pattern.freeFvarNamesList ps
  | .congruence _ t => t.freeFvarNames
  | .scopedStep p => p.target.freeFvarNames
  | _ => []

def stepPorts (f : Frame) (keys : List String) (p : Premise) : Bool :=
  match stepEndpoints p with
  | none => false
  | some (s,t) =>
    let d := Inputs.schematic.level f p
    s.freeFvarNames.all keys.contains &&
      DeterminedRequests.suppliedAt f f.sites d s &&
      NewReplies.returns f d t && t.freeFvarNames.all fun x => !keys.contains x

theorem call {p : Premise} {s t : Pattern}
    (ends : stepEndpoints p = some (s,t)) (ready : stepPorts f keys p)
    (known : Named a keys) (result : Bindings) :
    let d := Inputs.schematic.level f p
    Inputs.schematic.request? f a d s result = applyBindingsMoved? f.sites a d s ∧
    (∀ v, Inputs.schematic.outputs f d t v (Inputs.schematic.enter? a s result) = matchPattern t v) ∧
    ∀ v b, b ∈ matchPattern t v → Inputs.schematic.resolve? a s b result = mergeBindings a b := by
  simp only [stepPorts,ends,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    Bool.not_eq_true',Bool.eq_false_iff] at ready
  obtain ⟨⟨⟨held,input⟩,output⟩,fresh⟩ := ready
  exact NewReplies.call f (known.filled held) input output (known.fresh fun x m v => fresh x m (List.contains_iff_mem.mpr v)) result

theorem resultNames {p : Premise} {s t v : Pattern}
    (ends : stepEndpoints p = some (s,t)) (ready : stepPorts f keys p)
    (known : Named a keys) (hit : b ∈ matchPattern t v) (joined : mergeBindings a b = some c) :
    Named c (keys ++ introduced p) := by
  have names : introduced p = t.freeFvarNames := by
    cases p <;> simp only [stepEndpoints] at ends <;> cases ends <;> rfl
  simp only [stepPorts,ends,Bool.and_eq_true,NewReplies.returns,decide_eq_true_eq] at ready
  rw [names]
  exact known.merge (Named.of_match ready.1.2.1 hit) joined

#print axioms call
#print axioms resultNames

#print axioms answer_at


end Mettapedia.OSLF.NativeTypes.GeneratedLogic.PresentedColumns
