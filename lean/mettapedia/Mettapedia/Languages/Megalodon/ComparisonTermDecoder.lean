import Mettapedia.Languages.Megalodon.ComparisonQuestionSeed

/-! # Reading intermediate terms of a recorded conversion

The public term encoding uses one physical binder stack for term and type
variables. Decoding follows the two source placements under each binder.
Names and index spellings are resolved from the finite input and definition
vocabulary. Every returned term is written back and checked against the
complete physical pattern.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.TermDecoder
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open RuleModuleBindings (Name UNat Tp Tm)
open RuleModuleLazyConv (TermTrie)
open AuthoredTerms (Spelling under past)
open AuthoredConversion (Places)

structure Vocabulary where
  names : List Name := []
  indices : List UNat := []
  bound : Nat := 0

private def scanType (v : Vocabulary) : Tp → Vocabulary
  | .var i => {v with bound := max v.bound i.toNat}
  | .base i => {v with indices := i :: v.indices}
  | .arr a b => scanType (scanType v a) b
  | .all a => scanType v a
  | .prop => v

private def scanTerm (v : Vocabulary) : Tm → Vocabulary
  | .db i => {v with bound := max v.bound i.toNat}
  | .named n => {v with names := n :: v.names}
  | .prim i => {v with indices := i :: v.indices}
  | .app a b | .imp a b => scanTerm (scanTerm v a) b
  | .lam a b | .all a b => scanTerm (scanType v a) b
  | .typeApp f a => scanType (scanTerm v f) a
  | .typeLam b | .typeAll b => scanTerm v b

private def scanEntry (v : Vocabulary) (entry : Name × RuleModuleLazyConv.TermRanked) : Vocabulary :=
  match DerivedComparison.unfolding entry.2 with
  | none => v
  | some (_,body) => scanTerm {v with names := entry.1 :: v.names} body

def vocabulary (tt : TermTrie) (a b : Tm) : Vocabulary :=
  let v := (AuthoredConversion.entries tt).foldl scanEntry (scanTerm (scanTerm {} a) b)
  {v with names := v.names.eraseDups, indices := v.indices.eraseDups}

private def indexAt (place : Nat → Nat) (bound i : Nat) :=
  ((List.range (bound+1)).find? (fun n => place n == i)).map UNat.ofNat

def readType (s : Spelling) (v : Vocabulary) (τ : Nat → Nat) (limit : Nat) : Pattern → Option Tp
  | .bvar i => (indexAt τ limit i).map .var
  | .apply "Prop" [] => some .prop
  | .apply "Base" [.fvar x] => (v.indices.find? (fun i => s.index i == x)).map .base
  | .apply "Arr" [a,b] => return .arr (← readType s v τ limit a) (← readType s v τ limit b)
  | .apply "Forall" [.lambda none t] => (readType s v (under τ) (limit+1) t).map .all
  | _ => none
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  omega

private def readTerm (s : Spelling) (v : Vocabulary) (ρ τ : Nat → Nat) (limit : Nat) : Pattern → Option Tm
  | .bvar i => (indexAt ρ limit i).map .db
  | .apply "Named" [.fvar x] => (v.names.find? (fun n => s.name n == x)).map .named
  | .apply "Prim" [.fvar x] => (v.indices.find? (fun n => s.index n == x)).map .prim
  | .apply "App" [f,a] => return .app (← readTerm s v ρ τ limit f) (← readTerm s v ρ τ limit a)
  | .apply "Imp" [p,q] => return .imp (← readTerm s v ρ τ limit p) (← readTerm s v ρ τ limit q)
  | .apply "Lam" [a,.lambda none b] => return .lam (← readType s v τ limit a) (← readTerm s v (under ρ) (past τ) (limit+1) b)
  | .apply "All" [a,.lambda none b] => return .all (← readType s v τ limit a) (← readTerm s v (under ρ) (past τ) (limit+1) b)
  | .apply "TypeApp" [f,a] => return .typeApp (← readTerm s v ρ τ limit f) (← readType s v τ limit a)
  | .apply "TypeLam" [.lambda none b] => (readTerm s v (past ρ) (under τ) (limit+1) b).map .typeLam
  | .apply "TypeAll" [.lambda none b] => (readTerm s v (past ρ) (under τ) (limit+1) b).map .typeAll
  | _ => none
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals omega

def read (s : Spelling) (w : Places) (v : Vocabulary) (raw : Pattern) : Option Tm := do
  let t ← readTerm s v w.terms w.types v.bound raw
  guard (w.write s t == raw)
  return t

theorem read_sound {s w v raw t} (ok : read s w v raw = some t) : w.write s t = raw := by
  unfold read at ok
  obtain ⟨obj,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  by_cases same : w.write s obj = raw
  · have eq : obj = t := by simpa [same] using rest
    exact eq ▸ same
  · simp [same] at rest

/-- The vocabulary contains each literal, and the search interval covers
each source variable at the binder depth where it occurs. -/
def coversType (v : Vocabulary) (limit : Nat) : Tp → Prop
  | .var i => i.toNat ≤ limit
  | .base i => i ∈ v.indices
  | .prop => True
  | .arr a b => coversType v limit a ∧ coversType v limit b
  | .all b => coversType v (limit+1) b

def coversTerm (v : Vocabulary) (limit : Nat) : Tm → Prop
  | .db i => i.toNat ≤ limit
  | .named n => n ∈ v.names
  | .prim i => i ∈ v.indices
  | .app a b | .imp a b => coversTerm v limit a ∧ coversTerm v limit b
  | .lam a b | .all a b => coversType v limit a ∧ coversTerm v (limit+1) b
  | .typeApp f a => coversTerm v limit f ∧ coversType v limit a
  | .typeLam b | .typeAll b => coversTerm v (limit+1) b

theorem coversType_withBound (v : Vocabulary) (bound limit : Nat) (t : Tp) :
    coversType {v with bound} limit t ↔ coversType v limit t := by
  induction t generalizing limit <;> simp_all [coversType]

theorem coversTerm_withBound (v : Vocabulary) (bound limit : Nat) (t : Tm) :
    coversTerm {v with bound} limit t ↔ coversTerm v limit t := by
  induction t generalizing limit <;> simp_all [coversTerm,coversType_withBound]

private theorem find_image {α β : Type} [BEq β] [LawfulBEq β] {f : α → β}
    (inj : Function.Injective f) {xs : List α} {x} (mem : x ∈ xs) :
    xs.find? (fun y => f y == f x) = some x := by
  cases h : xs.find? (fun y => f y == f x) with
  | none => exact False.elim (List.find?_eq_none.mp h _ mem (beq_self_eq_true _))
  | some y =>
    have same := List.find?_some h
    exact congrArg some (inj (beq_iff_eq.mp same))

private theorem indexAt_place {ρ : Nat → Nat} (inj : Function.Injective ρ) (i : UNat) {limit}
    (inRange : i.toNat ≤ limit) : indexAt ρ limit (ρ i.toNat) = some i := by
  rw [indexAt,find_image inj (List.mem_range.mpr (Nat.lt_succ_of_le inRange))]
  simp [UNat.ofNat_toNat]

private theorem type_roundtrip (s : Spelling) (v : Vocabulary) (a : Tp) (τ : Nat → Nat)
    (inj : Function.Injective τ) (limit) (fits : coversType v limit a) :
    readType s v τ limit (AuthoredTerms.typeOf s τ a) = some a := by
  induction a generalizing τ limit with
  | var i => simp [AuthoredTerms.typeOf,readType,indexAt_place inj i fits]
  | prop => simp [AuthoredTerms.typeOf,readType]
  | base i => simp [AuthoredTerms.typeOf,readType,find_image s.index_injective fits]
  | arr a b ha hb => simp [AuthoredTerms.typeOf,readType,ha _ inj _ fits.1,hb _ inj _ fits.2]
  | all b ih => simp [AuthoredTerms.typeOf,readType,ih _ (AuthoredTerms.under_injective inj) _ fits]

private theorem term_roundtrip (s : Spelling) (v : Vocabulary) (a : Tm) (w : Places)
    (limit) (fits : coversTerm v limit a) :
    readTerm s v w.terms w.types limit (w.write s a) = some a := by
  induction a generalizing w limit with
  | db i => simp [Places.write,AuthoredTerms.termOf,readTerm,indexAt_place w.terms_injective i fits]
  | named n => simp [Places.write,AuthoredTerms.termOf,readTerm,find_image s.name_injective fits]
  | prim i => simp [Places.write,AuthoredTerms.termOf,readTerm,find_image s.index_injective fits]
  | app a b ha hb | imp a b ha hb =>
    have first := ha w limit fits.1
    have second := hb w limit fits.2
    simp only [Places.write] at first second
    simp [Places.write,AuthoredTerms.termOf,readTerm,first,second]
  | lam a b ih | all a b ih =>
    have body := ih w.underTerm (limit+1) fits.2
    simp only [Places.underTerm,Places.write] at body
    simp [Places.write,AuthoredTerms.termOf,readTerm,body,type_roundtrip s v a _ w.types_injective _ fits.1]
  | typeApp f a ih =>
    have head_ := ih w limit fits.1
    simp only [Places.write] at head_
    simp [Places.write,AuthoredTerms.termOf,readTerm,head_,type_roundtrip s v a _ w.types_injective _ fits.2]
  | typeLam b ih | typeAll b ih =>
    have body := ih w.underType (limit+1) fits
    simp only [Places.underType,Places.write] at body
    simp [Places.write,AuthoredTerms.termOf,readTerm,body]

theorem read_written (s : Spelling) (w : Places) (v : Vocabulary) (t : Tm)
    (fits : coversTerm v v.bound t) : read s w v (w.write s t) = some t := by
  simp [read,term_roundtrip s v t w v.bound fits]

private theorem find_present {α β : Type} [BEq β] [LawfulBEq β] {f : α → β}
    (inj : Function.Injective f) {xs : List α} {x} :
    (xs.find? (fun y => f y == f x)).isSome = true ↔ x ∈ xs := by
  constructor
  · intro found
    obtain ⟨y,mem,test⟩ := List.find?_isSome.mp found
    exact inj (beq_iff_eq.mp test) ▸ mem
  · intro mem; rw [find_image inj mem]; rfl

private theorem pair_present {α β γ : Type} (a : Option α) (b : Option β) (f : α → β → γ) :
    (do return f (← a) (← b) : Option γ).isSome = true ↔ a.isSome = true ∧ b.isSome = true := by
  cases a <;> cases b <;> simp

private theorem index_present {ρ : Nat → Nat} (inj : Function.Injective ρ) (i : UNat) (limit) :
    (indexAt ρ limit (ρ i.toNat)).isSome = true ↔ i.toNat ≤ limit := by
  simp only [indexAt,Option.isSome_map,find_present inj,List.mem_range,Nat.lt_succ_iff]

private theorem type_present (s : Spelling) (v : Vocabulary) (t : Tp) (τ : Nat → Nat)
    (inj : Function.Injective τ) (limit) :
    (readType s v τ limit (AuthoredTerms.typeOf s τ t)).isSome = true ↔ coversType v limit t := by
  induction t generalizing τ limit with
  | var i => simp [AuthoredTerms.typeOf,readType,coversType,index_present inj]
  | prop => simp [AuthoredTerms.typeOf,readType,coversType]
  | base i => simp [AuthoredTerms.typeOf,readType,coversType,find_present s.index_injective]
  | arr a b ha hb =>
    simpa only [AuthoredTerms.typeOf,readType,coversType,pair_present] using
      and_congr (ha τ inj limit) (hb τ inj limit)
  | all b ih =>
    simpa only [AuthoredTerms.typeOf,readType,coversType,Option.isSome_map] using
      ih (under τ) (AuthoredTerms.under_injective inj) (limit+1)

private theorem term_present (s : Spelling) (v : Vocabulary) (t : Tm) (w : Places) (limit) :
    (readTerm s v w.terms w.types limit (w.write s t)).isSome = true ↔ coversTerm v limit t := by
  induction t generalizing w limit with
  | db i => simp [Places.write,AuthoredTerms.termOf,readTerm,coversTerm,index_present w.terms_injective]
  | named n => simp [Places.write,AuthoredTerms.termOf,readTerm,coversTerm,find_present s.name_injective]
  | prim i => simp [Places.write,AuthoredTerms.termOf,readTerm,coversTerm,find_present s.index_injective]
  | app a b ha hb | imp a b ha hb =>
    simpa only [Places.write,AuthoredTerms.termOf,readTerm,coversTerm,pair_present] using and_congr (ha w limit) (hb w limit)
  | lam a b ih | all a b ih =>
    simpa only [Places.underTerm,Places.write,AuthoredTerms.termOf,readTerm,coversTerm,pair_present] using
      and_congr (type_present s v a w.types w.types_injective limit) (ih w.underTerm (limit+1))
  | typeApp f a ih =>
    simpa only [Places.write,AuthoredTerms.termOf,readTerm,coversTerm,pair_present] using
      and_congr (ih w limit) (type_present s v a w.types w.types_injective limit)
  | typeLam b ih | typeAll b ih =>
    simpa only [Places.underType,Places.write,AuthoredTerms.termOf,readTerm,coversTerm,Option.isSome_map] using
      ih w.underType (limit+1)

/-- Exact domain of the two-sorted physical decoder, for arbitrary raw
patterns and arbitrary injective placements of each kind of variable. -/
theorem read_iff {s w v raw t} : read s w v raw = some t ↔ w.write s t = raw ∧ coversTerm v v.bound t := by
  constructor
  · intro ok
    obtain rfl := read_sound ok
    refine ⟨rfl,(term_present s v t w v.bound).mp ?_⟩
    obtain ⟨u,seen,_⟩ := Option.bind_eq_some_iff.mp ok
    rw [seen]; rfl
  · rintro ⟨rfl,fits⟩; exact read_written _ _ _ _ fits

private structure Extension (v u : Vocabulary) : Prop where
  names : v.names ⊆ u.names
  indices : v.indices ⊆ u.indices
  bound : v.bound ≤ u.bound

private theorem Extension.refl (v : Vocabulary) : Extension v v := ⟨fun _ h => h,fun _ h => h,le_rfl⟩

private theorem Extension.trans {a b c} (ab : Extension a b) (bc : Extension b c) : Extension a c :=
  ⟨fun _ h => bc.names (ab.names h),fun _ h => bc.indices (ab.indices h),ab.bound.trans bc.bound⟩

private theorem extendType {v u : Vocabulary} (e : Extension v u) (a : Tp) {n m : Nat}
    (le : n ≤ m) (fits : coversType v n a) : coversType u m a := by
  induction a generalizing n m with
  | var i => exact Nat.le_trans fits le
  | prop => trivial
  | base i => exact e.indices fits
  | arr _ _ first second => exact ⟨first le fits.1,second le fits.2⟩
  | all _ body => exact body (Nat.succ_le_succ le) fits

/-- Source support keeps separate bounds for the term and type variables.
Only the matching namespace grows under a binder. -/
def inScope (v : Vocabulary) (terms types : Nat) : Tm → Prop
  | .db i => i.toNat ≤ terms
  | .named n => n ∈ v.names
  | .prim i => i ∈ v.indices
  | .app a b | .imp a b => inScope v terms types a ∧ inScope v terms types b
  | .lam a b | .all a b => coversType v types a ∧ inScope v (terms+1) types b
  | .typeApp f a => inScope v terms types f ∧ coversType v types a
  | .typeLam b | .typeAll b => inScope v terms (types+1) b

private theorem extendScope {v u : Vocabulary} (e : Extension v u) (a : Tm) {m k n l : Nat}
    (terms : m ≤ n) (types : k ≤ l) (fits : inScope v m k a) : inScope u n l a := by
  induction a generalizing m k n l with
  | db i => exact Nat.le_trans fits terms
  | named i => exact e.names fits
  | prim i => exact e.indices fits
  | app _ _ first second | imp _ _ first second => exact ⟨first terms types fits.1,second terms types fits.2⟩
  | lam a b body | all a b body => exact ⟨extendType e a types fits.1,body (Nat.succ_le_succ terms) types fits.2⟩
  | typeApp f a fn => exact ⟨fn terms types fits.1,extendType e a types fits.2⟩
  | typeLam _ body | typeAll _ body => exact body terms (Nat.succ_le_succ types) fits

theorem inScope_mono {v : Vocabulary} {m k n l : Nat} {t : Tm} (terms : m ≤ n) (types : k ≤ l)
    (fits : inScope v m k t) : inScope v n l t := extendScope (.refl v) t terms types fits

theorem coversType_mono {v : Vocabulary} {k l : Nat} {t : Tp} (le : k ≤ l) (h : coversType v k t) :
    coversType v l t := extendType (.refl v) t le h

theorem inScope_covers {v : Vocabulary} {m k n : Nat} {t : Tm} (terms : m ≤ n) (types : k ≤ n)
    (fits : inScope v m k t) : coversTerm v n t := by
  induction t generalizing m k n with
  | db _ => exact Nat.le_trans fits terms
  | named _ | prim _ => exact fits
  | app _ _ p q | imp _ _ p q => exact ⟨p terms types fits.1,q terms types fits.2⟩
  | lam _ _ body | all _ _ body =>
    exact ⟨coversType_mono types fits.1,body (Nat.succ_le_succ terms) (Nat.le_succ_of_le types) fits.2⟩
  | typeApp _ _ fn => exact ⟨fn terms types fits.1,coversType_mono types fits.2⟩
  | typeLam _ body | typeAll _ body => exact body (Nat.le_succ_of_le terms) (Nat.succ_le_succ types) fits

theorem inScope_withBound (v : Vocabulary) (bound m k : Nat) (t : Tm) :
    inScope {v with bound} m k t ↔ inScope v m k t := by
  induction t generalizing m k <;> simp_all [inScope,coversType_withBound]

private theorem scan_type (v : Vocabulary) (a : Tp) :
    let u := scanType v a; Extension v u ∧ coversType u u.bound a := by
  induction a generalizing v with
  | var i => exact ⟨⟨fun _ h => h,fun _ h => h,Nat.le_max_left ..⟩,Nat.le_max_right ..⟩
  | base i => exact ⟨⟨fun _ h => h,fun _ h => List.mem_cons_of_mem _ h,le_rfl⟩,List.mem_cons_self⟩
  | prop => exact ⟨.refl _,trivial⟩
  | arr a b ha hb =>
    obtain ⟨p,first⟩ := ha v
    obtain ⟨q,second⟩ := hb (scanType v a)
    exact ⟨p.trans q,extendType q a q.bound first,second⟩
  | all b ih =>
    obtain ⟨p,body⟩ := ih v
    exact ⟨p,extendType (.refl _) b (Nat.le_succ _) body⟩

private theorem scan_term (v : Vocabulary) (a : Tm) :
    let u := scanTerm v a; Extension v u ∧ inScope u u.bound u.bound a := by
  induction a generalizing v with
  | db i => exact ⟨⟨fun _ h => h,fun _ h => h,Nat.le_max_left ..⟩,Nat.le_max_right ..⟩
  | prim i => exact ⟨⟨fun _ h => h,fun _ h => List.mem_cons_of_mem _ h,le_rfl⟩,List.mem_cons_self⟩
  | named n => exact ⟨⟨fun _ h => List.mem_cons_of_mem _ h,fun _ h => h,le_rfl⟩,List.mem_cons_self⟩
  | app a b ha hb | imp a b ha hb =>
    obtain ⟨p,first⟩ := ha v
    obtain ⟨q,second⟩ := hb (scanTerm v a)
    exact ⟨p.trans q,extendScope q a q.bound q.bound first,second⟩
  | lam a b hb | all a b hb =>
    obtain ⟨p,first⟩ := scan_type v a
    obtain ⟨q,body⟩ := hb (scanType v a)
    exact ⟨p.trans q,extendType q a q.bound first,extendScope (.refl _) b (Nat.le_succ _) le_rfl body⟩
  | typeApp f a hf =>
    obtain ⟨p,first⟩ := hf v
    obtain ⟨q,second⟩ := scan_type (scanTerm v f) a
    exact ⟨p.trans q,extendScope q f q.bound q.bound first,second⟩
  | typeLam b hb | typeAll b hb =>
    obtain ⟨p,body⟩ := hb v
    exact ⟨p,extendScope (.refl _) b le_rfl (Nat.le_succ _) body⟩

private theorem scan_entries (v : Vocabulary) (ds : List (Name × RuleModuleLazyConv.TermRanked)) :
    Extension v (ds.foldl scanEntry v) := by
  induction ds generalizing v with
  | nil => exact .refl _
  | cons d ds ih =>
    apply Extension.trans (c := ds.foldl scanEntry (scanEntry v d)) _ (ih _)
    unfold scanEntry
    split
    · exact .refl _
    · rename_i _ body _
      exact (show Extension v {v with names := d.1 :: v.names} from
        ⟨fun _ h => List.mem_cons_of_mem _ h,fun _ h => h,le_rfl⟩).trans (scan_term _ body).1

/-- Every original comparison input, including an open one, decodes in
the dictionary computed by the public observer on that very question. -/
theorem inputs_inScope (tt : TermTrie) (a b : Tm) :
    let v := vocabulary tt a b
    inScope v v.bound v.bound a ∧ inScope v v.bound v.bound b := by
  obtain ⟨_,first⟩ := scan_term ({} : Vocabulary) a
  obtain ⟨second,body⟩ := scan_term (scanTerm {} a) b
  let base := scanTerm (scanTerm {} a) b
  let all_ := (AuthoredConversion.entries tt).foldl scanEntry base
  have ext := scan_entries base (AuthoredConversion.entries tt)
  have tidy : Extension all_ (vocabulary tt a b) :=
    ⟨fun _ h => List.mem_eraseDups.mpr h,fun _ h => List.mem_eraseDups.mpr h,le_rfl⟩
  have both := ext.trans tidy
  exact ⟨extendScope (second.trans both) a (second.bound.trans both.bound) (second.bound.trans both.bound) first,
    extendScope both b both.bound both.bound body⟩

theorem read_inputs (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) :
    let v := vocabulary tt a b
    read s w v (w.write s a) = some a ∧ read s w v (w.write s b) = some b := by
  obtain ⟨ha,hb⟩ := inputs_inScope tt a b
  exact ⟨read_written s w _ _ (inScope_covers le_rfl le_rfl ha),read_written s w _ _ (inScope_covers le_rfl le_rfl hb)⟩

private theorem covers_entry (v : Vocabulary) (ds : List (Name × RuleModuleLazyConv.TermRanked))
    {name e rank body} (member : (name,e) ∈ ds) (unfolds : DerivedComparison.unfolding e = some (rank,body)) :
    let u := ds.foldl scanEntry v
    name ∈ u.names ∧ inScope u u.bound u.bound body := by
  induction ds generalizing v with
  | nil => contradiction
  | cons d ds ih =>
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨keeps,hasBody⟩ := scan_term {v with names := name :: v.names} body
      let u := scanTerm {v with names := name :: v.names} body
      have tail_ := scan_entries u ds
      simpa only [List.foldl_cons,scanEntry,unfolds] using
        And.intro (tail_.names (keeps.names List.mem_cons_self)) (extendScope tail_ body tail_.bound tail_.bound hasBody)
    · exact ih (scanEntry v d) later

/-- Every available definition name and body decodes, under either
placement of variables and even in the presence of unrelated entries. -/
theorem definition_inScope (tt : TermTrie) (a b : Tm)
    {name e rank body} (member : (name,e) ∈ AuthoredConversion.entries tt)
    (unfolds : DerivedComparison.unfolding e = some (rank,body)) :
    let v := vocabulary tt a b
    name ∈ v.names ∧ inScope v v.bound v.bound body := by
  let base := scanTerm (scanTerm {} a) b
  let u := (AuthoredConversion.entries tt).foldl scanEntry base
  obtain ⟨hasName,hasBody⟩ := covers_entry base _ member unfolds
  have tidy : Extension u (vocabulary tt a b) :=
    ⟨fun _ h => List.mem_eraseDups.mpr h,fun _ h => List.mem_eraseDups.mpr h,le_rfl⟩
  exact ⟨tidy.names hasName,extendScope tidy body tidy.bound tidy.bound hasBody⟩

theorem read_definition (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm)
    {name e rank body} (member : (name,e) ∈ AuthoredConversion.entries tt)
    (unfolds : DerivedComparison.unfolding e = some (rank,body)) :
    let v := vocabulary tt a b
    read s w v (w.write s (.named name)) = some (.named name) ∧ read s w v (w.write s body) = some body := by
  obtain ⟨hn,hb⟩ := definition_inScope tt a b member unfolds
  exact ⟨read_written s w _ _ hn,read_written s w _ _ (inScope_covers le_rfl le_rfl hb)⟩

end Mettapedia.Languages.Megalodon.ComparisonText.TermDecoder
