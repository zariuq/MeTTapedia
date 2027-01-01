module

public import Mettapedia.GSLT.Compilation.Correctness.NameApartness
public import Mettapedia.GSLT.Compilation.Correctness.OrderedQueryEvidence

/-!
# Reading a native conditional proof one declaration at a time

A pass reads all nonrecursive conditions, including all quantified
bodies, and exposes each recursive step as an ordered obligation.
An element is rebound using its own occurrence and leaves no new
bindings in its siblings or the continuation. The same read supplies
the native observation and the more discriminating query observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

variable (v : View) (E : RelationEnv) (L : LanguageDef.Source)

def query (s : Frame) (bs : Bindings) (label : String) (args : List Pattern)
    (z : Bindings) : Option Mark := do
  let request ← Guard.offer (some s) bs args
  let rs := replies E L s bs label args z
  guard (rs ≠ [])
  return .query s.depth label request z (v.keep rs)

def freshness (s : Frame) (bs : Bindings) (test : FreshnessCondition)
    (z : Bindings) : Option Mark := do
  let t ← Guard.subject (some s) bs test.term
  let x ← Guard.nameAt (some s) bs test.varName
  guard (NameApartness.permits t x ∧ z = bs)
  return .fresh s.depth t x z

def base (s : Frame) (bs : Bindings) (z : Bindings) : Premise → Option Mark
  | .relationQuery label args => query v E L s bs label args z
  | .freshness c => freshness s bs c z
  | _ => none

mutual

def one (s : Frame) (bs : Bindings) (p : Premise) : Witness → Option (List Mark × Bindings)
  | .base z => (base v E L s bs z p).map (fun h => ([h],z))
  | .premiseStep w y ms z =>
    (extract s bs p (.premiseStep w y ms z)).map (fun h => ([.step h.1],h.2))
  | .forAll ws => do
    let .forAll col x body := p | none
    let .collection k xs none ← bs.lookup col | none
    let fr := schematic.localSites s col x body
    let marks ← members fr bs x body 0 xs ws
    return (.group fr.depth k col x xs :: marks,bs)
  | .rule .. => none

def members (s : Frame) (bs : Bindings) (x : String) (p : Premise) (i : Nat) :
    List Pattern → List Witness → Option (List Mark)
  | [],[] => some []
  | t :: ts,w :: ws => do
    let (here,_) ← one s (bindParameter bs x t) p w
    let rest ← members s bs x p (i+1) ts ws
    return .member i t :: (here ++ rest)
  | _,_ => none
end

def sequence (s : Frame) (bs : Bindings) :
    List Premise → List Witness → Option (List Mark × Bindings)
  | [],[] => some ([],bs)
  | p :: ps,w :: ws => do
    let (here,mid) ← one v E L s bs p w
    let (rest,z) ← sequence (schematic.next s) mid ps ws
    return (here ++ rest,z)
  | _,_ => none

def read (a : Call) : Option (List Mark) := do
  let .rule i bs ws := a.proof | none
  let r ← L.rewrites[i]?
  guard (bs ∈ schematic.matchLeft r a.start)
  let (seen,z) ← sequence v E L (schematic.start r) bs r.premises ws
  guard (ruleReduct? r z .schematic = some a.finish)
  return seen

def Supplied (ms : List Mark) := ∀ c ∈ calls ms, c.valid E L

theorem supplied_append (ms ns : List Mark) :
    Supplied E L (ms ++ ns) ↔ Supplied E L ms ∧ Supplied E L ns := by
  unfold Supplied
  rw [calls_append,List.forall_mem_append]

variable {s : Frame} {bs z : Bindings} {p : Premise} {m : Mark} {w : Witness}
  {ms : List Mark} {label : String} {args : List Pattern}

theorem query_iff :
    (∃ h, query v E L s bs label args z = some h) ↔
      z ∈ Guard.observe (some s) E L bs (.relationQuery label args) := by
  rw [← replies_iff]
  constructor
  · rintro ⟨h,read⟩
    simp only [query,Option.bind_eq_bind,Option.bind_eq_some_iff] at read
    obtain ⟨_,_,_,ok,_⟩ := read
    exact passed ok
  · intro nonempty
    obtain ⟨a,request⟩ := has_request nonempty
    exact ⟨.query s.depth label a z (v.keep (replies E L s bs label args z)),
      by simp [query,request,guard,nonempty]⟩

theorem fresh_iff (c : FreshnessCondition) :
    (∃ h, freshness s bs c z = some h) ↔
      z ∈ Guard.observe (some s) E L bs (.freshness c) := by
  rw [Guard.read_fresh,Guard.fresh]
  cases ht : Guard.subject (some s) bs c.term <;>
    cases hx : Guard.nameAt (some s) bs c.varName <;>
    simp [freshness,ht,hx,guard,NameApartness.permits_eq]
  split <;> simp_all

theorem base_empty (h : base v E L s bs z p = some m) : m.step? = none := by
  cases p <;> simp only [base,query,freshness,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  case freshness => obtain ⟨_,_,_,_,_,_,rfl⟩ := h; rfl
  case relationQuery => obtain ⟨_,_,_,_,rfl⟩ := h; rfl
  all_goals contradiction

theorem base_iff :
    (∃ h, base v E L s bs z p = some h) ↔
      isBase p ∧ z ∈ Guard.observe (some s) E L bs p := by
  cases p with
  | relationQuery => exact (query_iff v E L).trans (and_iff_right rfl).symm
  | freshness c => exact (fresh_iff E L c).trans (and_iff_right rfl).symm
  | _ => simp [base,isBase]

theorem group_iff {col x : String} {ws : List Witness} :
    one v E L s bs (.forAll col x p) (.forAll ws) = some (ms,z) ↔
      ∃ k ts ns, bs.lookup col = some (.collection k ts none) ∧
        members v E L (schematic.localSites s col x p) bs x p 0 ts ws = some ns ∧
        ms = .group (schematic.localSites s col x p).depth k col x ts :: ns ∧ z = bs := by
  cases h : bs.lookup col with
  | none => simp [one,h]
  | some value =>
    cases value <;> simp [one,h]
    case collection k xs rest =>
      cases rest <;> simp [Option.bind_eq_some_iff]
      exact exists_congr fun ns => and_congr_right fun _ => and_congr eq_comm eq_comm

mutual
theorem one_iff : ∀ (w : Witness) {s : Frame} {bs z : Bindings} {p : Premise},
    (∃ ms, one v E L s bs p w = some (ms,z) ∧ Supplied E L ms) ↔
      PremiseValid E L s bs p w z
  | .base result,s,bs,z,p => by
    constructor
    · rintro ⟨ms,read,_⟩
      rw [one] at read
      obtain ⟨m,hit,eq⟩ := Option.map_eq_some_iff.mp read
      cases eq
      obtain ⟨basic,ok⟩ := (base_iff v E L).mp ⟨_,hit⟩
      exact .base basic ok
    · intro ok
      cases ok with
      | base basic hold =>
        obtain ⟨m,hit⟩ := (base_iff v E L).mpr ⟨basic,hold⟩
        exact ⟨[m],by simp [one,hit],by
          simp [Supplied,calls,base_empty v E L hit]⟩
  | .premiseStep d y ms result,s,bs,z,p => by
    constructor
    · rintro ⟨marks,read,supply⟩
      rw [one] at read
      obtain ⟨⟨c,r⟩,hit,eq⟩ := Option.map_eq_some_iff.mp read
      cases eq
      exact (extract_iff.mp ⟨c,hit,supply _ List.mem_cons_self⟩).2
    · intro ok
      obtain ⟨c,hit,supply⟩ := extract_iff.mpr ⟨⟨_,_,_,_,rfl⟩,ok⟩
      exact ⟨[.step c],by simp [one,hit],by simpa [Supplied,calls,List.filterMap_cons,Mark.step?]⟩
  | .rule ..,_,_,_,_ => by
    constructor
    · rintro ⟨_,h,_⟩; cases h
    · intro h; cases h
  | .forAll ws,s,bs,z,p => by
    cases p with
    | forAll col x body =>
      constructor
      · rintro ⟨marks,h,supply⟩
        obtain ⟨k,ts,ns,lookup,read,rfl,rfl⟩ := (group_iff v E L).mp h
        exact .forAll lookup ((members_iff ws 0).mp ⟨ns,read,supply⟩)
      · intro ok
        cases ok with
        | @forAll _ _ _ _ _ k ts _ found valid =>
          obtain ⟨ns,read,supply⟩ := (members_iff ws 0).mpr valid
          exact ⟨_,(group_iff v E L).mpr ⟨k,ts,ns,found,read,rfl,rfl⟩,supply⟩
    | _ =>
      constructor
      · rintro ⟨_,h,_⟩; cases h
      · intro h; cases h

theorem members_iff : ∀ (ws : List Witness) (i : Nat) {s : Frame} {bs : Bindings}
    {x : String} {p : Premise} {ts : List Pattern},
    (∃ ms, members v E L s bs x p i ts ws = some ms ∧ Supplied E L ms) ↔
      ForAllValid E L s bs x p ts ws
  | [],_,_,_,_,_,ts => by
    cases ts with
    | nil =>
      exact ⟨fun _ => .nil,fun _ => ⟨[],rfl,fun _ h => nomatch h⟩⟩
    | cons =>
      constructor
      · rintro ⟨_,h,_⟩; cases h
      · intro h; cases h
  | w :: ws,i,s,bs,x,p,ts => by
    cases ts with
    | nil =>
      constructor
      · rintro ⟨_,h,_⟩; cases h
      · intro h; cases h
    | cons element ts =>
      constructor
      · rintro ⟨ms,h,supply⟩
        simp only [members,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨⟨here,z⟩,hit,rest,found,rfl⟩ := h
        obtain ⟨first,last⟩ := (supplied_append E L here rest).mp supply
        exact .cons ((one_iff w).mp ⟨here,hit,first⟩)
          ((members_iff ws (i+1)).mp ⟨rest,found,last⟩)
      · intro valid
        cases valid with
        | cons one more =>
          obtain ⟨h,head,hvalid⟩ := (one_iff w).mpr one
          obtain ⟨t,tail,tvalid⟩ := (members_iff ws (i+1)).mpr more
          exact ⟨.member i element :: (h ++ t),by simp [members,head,tail],
            (supplied_append E L h t).mpr ⟨hvalid,tvalid⟩⟩
end

theorem sequence_iff {ws : List Witness} {ps : List Premise} :
    (∃ ms, sequence v E L s bs ps ws = some (ms,z) ∧ Supplied E L ms) ↔
      PremisesValid E L s bs ps ws z := by
  induction ps generalizing s bs ws with
  | nil =>
    cases ws with
    | nil =>
      constructor
      · rintro ⟨_,h,_⟩
        cases h
        exact .nil _
      · intro h
        cases h
        exact ⟨[],rfl,fun _ h => nomatch h⟩
    | cons =>
      constructor
      · rintro ⟨_,h,_⟩; cases h
      · intro h; cases h
  | cons p ps ih =>
    cases ws with
    | nil =>
      constructor
      · rintro ⟨_,h,_⟩; cases h
      · intro h; cases h
    | cons w ws =>
      constructor
      · rintro ⟨ms,h,supply⟩
        simp only [sequence,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨⟨first,m⟩,head,⟨rest,t⟩,tail,rfl,rfl⟩ := h
        obtain ⟨left,right⟩ := (supplied_append E L first rest).mp supply
        exact .cons ((one_iff v E L w).mp ⟨_,head,left⟩) (ih.mp ⟨_,tail,right⟩)
      · intro valid
        cases valid with
        | cons here more =>
          obtain ⟨xs,head,left⟩ := (one_iff v E L w).mpr here
          obtain ⟨ys,tail,right⟩ := ih.mpr more
          exact ⟨xs ++ ys,by simp [sequence,head,tail],(supplied_append E L xs ys).mpr ⟨left,right⟩⟩

/-- All four native witness constructors have been accounted for.
There is no syntactic restriction on the proof in this equivalence. -/
theorem read_iff (a : Call) :
    (∃ ms, read v E L a = some ms ∧ Supplied E L ms) ↔ a.valid E L := by
  obtain ⟨depth,x,w,y⟩ := a
  change _ ↔ StepValid E L x w y
  constructor
  · rintro ⟨ms,h,supply⟩
    cases w <;> try contradiction
    case rule i b ws =>
      simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨r,site,_,initial,⟨marks,final⟩,seen,_,out,rfl⟩ := h
      exact .rule site (passed initial) ((sequence_iff v E L).mp ⟨_,seen,supply⟩) (passed out)
  · intro valid
    cases valid with
    | rule found initial args last =>
      obtain ⟨ms,seen,supply⟩ := (sequence_iff v E L).mpr args
      exact ⟨ms,by simp [read,found,initial,seen,last,guard],supply⟩

#print axioms read_iff
#print axioms one_iff
#print axioms members_iff
#print axioms base_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native
