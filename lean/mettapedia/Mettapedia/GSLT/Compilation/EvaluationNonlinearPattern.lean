import Mettapedia.GSLT.Compilation.EvaluationConstructorEquality
import Mettapedia.OSLF.Framework.PredFiniteSufficient

/-! # Compiling repeated metavariables into first-occurrence comparisons

A constructor test records the encountered metavariables in field order.
Each later occurrence is compared with the first binding of its name.
The original reference matcher remains responsible for the successful
rule occurrence and its substitution.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ConstructorEquality
open Mettapedia.OSLF.MeTTaIL Syntax Match
open Mettapedia.OSLF.Framework.PredFiniteSufficient (BindingsValued lookupOrFvar matchPattern_applyBindings_complete)
open LinearRootPatterns (shape shapes)

mutual
def captures : Pattern → Pattern → Option Bindings
  | .fvar x,t => some [(x,t)]
  | .apply c ps,.apply d ts => if c == d then captureArgs ps ts else none
  | _,_ => none
def captureArgs : List Pattern → List Pattern → Option Bindings
  | [],[] => some []
  | p::ps,t::ts => do return (← captures p t) ++ (← captureArgs ps ts)
  | _,_ => none
end

private theorem valued_append (a b : Bindings) (f : String → Pattern) :
    BindingsValued (a++b) f ↔ BindingsValued a f ∧ BindingsValued b f := by
  simp only [BindingsValued,List.mem_append]
  grind

mutual
theorem captured_fill : ∀ (p t : Pattern) {rs}, captures p t = some rs →
    isMatchCorrectAux p = true ∧ ∀ env, applyBindings env p = t ↔ BindingsValued rs (lookupOrFvar env)
  | .fvar x,t,_,got => by
    cases got
    refine ⟨rfl,?_⟩
    intro env
    simp [BindingsValued,lookupOrFvar,eq_comm]
  | .apply c ps,.apply d ts,rs,got => by
    simp only [captures] at got
    split at got <;> try contradiction
    rename_i same
    obtain rfl := beq_iff_eq.mp same
    obtain ⟨valid,eq⟩ := captured_args_fill ps ts got
    exact ⟨valid,fun env => by simpa [applyBindings.eq_def] using eq env⟩
  | .apply ..,.bvar _,_,h | .apply ..,.fvar _,_,h | .apply ..,.lambda ..,_,h
    | .apply ..,.multiLambda ..,_,h | .apply ..,.subst ..,_,h | .apply ..,.collection ..,_,h
    | .bvar _,_,_,h | .lambda ..,_,_,h | .multiLambda ..,_,_,h | .subst ..,_,_,h
    | .collection ..,_,_,h => by cases h
theorem captured_args_fill : ∀ (ps ts : List Pattern) {rs}, captureArgs ps ts = some rs →
    isMatchCorrectListAux ps = true ∧ ∀ env, ps.map (applyBindings env) = ts ↔ BindingsValued rs (lookupOrFvar env)
  | [],[],_,got => by cases got; simp [BindingsValued,isMatchCorrectListAux]
  | [],_::_,_,h | _::_,[],_,h => by cases h
  | p::ps,t::ts,rs,got => by
    obtain ⟨a,one,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨b,rest,e⟩ := Option.bind_eq_some_iff.mp more
    cases e
    obtain ⟨ok₁,body⟩ := captured_fill p t one
    obtain ⟨ok₂,tail⟩ := captured_args_fill ps ts rest
    refine ⟨Bool.and_eq_true_iff.mpr ⟨ok₁,ok₂⟩,?_⟩
    intro env
    simp only [List.map_cons,List.cons.injEq,body env,tail env,valued_append]
end

mutual
private theorem captures_filled (env : Bindings) : ∀ (p : Pattern) {s}, shape p = some s →
    (captures p (applyBindings env p)).isSome = true
  | .fvar _,_,_ => rfl
  | .apply c ps,_,ok => by
    obtain ⟨ss,ok',_⟩ := Option.bind_eq_some_iff.mp ok
    rw [applyBindings.eq_def]
    change (if c == c then captureArgs ps (ps.map (applyBindings env)) else none).isSome = true
    simpa only [beq_self_eq_true,ite_true] using args_filled env ps ok'
  | .bvar _,_,ok | .lambda ..,_,ok | .multiLambda ..,_,ok | .subst ..,_,ok | .collection ..,_,ok => by cases ok
private theorem args_filled (env : Bindings) : ∀ (ps : List Pattern) {ss}, shapes ps = some ss →
    (captureArgs ps (ps.map (applyBindings env))).isSome = true
  | [],_,_ => rfl
  | p::ps,_,ok => by
    obtain ⟨_,one,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,rest,_⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,first⟩ := Option.isSome_iff_exists.mp (captures_filled env p one)
    obtain ⟨_,others⟩ := Option.isSome_iff_exists.mp (args_filled env ps rest)
    simp [captureArgs,first,others,pure]
end

structure Comparisons where
  bindings : Bindings
  work : Work

def comparisons (sort : String → String) : Bindings → Bindings → Comparisons
  | [],seen => ⟨seen,[]⟩
  | (x,v)::rs,seen =>
    match seen.lookup x with
    | none => comparisons sort rs ((x,v)::seen)
    | some first =>
      let tail := comparisons sort rs seen
      Comparisons.mk tail.bindings (Pair.mk (sort x) first v :: tail.work)

private theorem lookup_cons (x y : String) (v : Pattern) (b : Bindings) :
    Bindings.lookup ((x,v)::b) y = if x == y then some v else b.lookup y := by
  by_cases eq : x = y <;> simp [Bindings.lookup,eq]

private theorem lookup_member {seen : Bindings} {x v} (got : seen.lookup x = some v) : (x,v) ∈ seen := by
  obtain ⟨⟨y,z⟩,found,e⟩ := Option.map_eq_some_iff.mp got
  have key := List.find?_some found
  change (y == x) = true at key
  obtain rfl : y = x := eq_of_beq key
  cases e
  exact List.mem_of_find?_eq_some found

private theorem retains (sort) (rs seen : Bindings) {x v} (got : seen.lookup x = some v) :
    (comparisons sort rs seen).bindings.lookup x = some v := by
  induction rs generalizing seen with
  | nil => exact got
  | cons a rs ih =>
    obtain ⟨y,z⟩ := a
    cases h : seen.lookup y with
    | none =>
      have diff : y ≠ x := fun eq => by subst y; simp [h] at got
      simpa [comparisons,h] using ih ((y,z)::seen) (by simpa [lookup_cons,diff] using got)
    | some first => simpa [comparisons,h] using ih seen got

private theorem lookup_fill {env : Bindings} {x v} (got : env.lookup x = some v) : lookupOrFvar env x = v := by
  obtain ⟨⟨_,_⟩,found,e⟩ := Option.map_eq_some_iff.mp got
  simpa only [lookupOrFvar,applyBindings.eq_def,found] using e

theorem comparisons_fills (sort) (rs seen : Bindings) (pass : agrees (comparisons sort rs seen).work = true) :
    BindingsValued rs (lookupOrFvar (comparisons sort rs seen).bindings) := by
  induction rs generalizing seen with
  | nil => simp [BindingsValued]
  | cons a rs ih =>
    obtain ⟨x,v⟩ := a
    cases h : seen.lookup x with
    | none =>
      simp only [comparisons,h] at pass ⊢
      have value := lookup_fill (retains sort rs ((x,v)::seen) (x := x) (v := v) (by simp [lookup_cons]))
      intro y z member
      rcases List.mem_cons.mp member with e | later
      · cases e; exact value.symm
      · exact ih _ pass y z later
    | some first =>
      simp only [comparisons,h,agrees,List.all_cons,Bool.and_eq_true] at pass ⊢
      have value := lookup_fill (retains sort rs seen h)
      have same : first = v := eq_of_beq pass.1
      intro y z member
      rcases List.mem_cons.mp member with e | later
      · cases e; exact same.symm.trans value.symm
      · exact ih _ pass.2 y z later

theorem comparisons_pass (sort) (rs seen : Bindings) (f : String → Pattern)
    (old : BindingsValued seen f) (values : BindingsValued rs f) : agrees (comparisons sort rs seen).work = true := by
  induction rs generalizing seen with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨x,v⟩ := a
    have right := values x v List.mem_cons_self
    have tail : BindingsValued rs f := fun y w m => values y w (List.mem_cons_of_mem _ m)
    cases h : seen.lookup x with
    | none =>
      simp only [comparisons,h]
      apply ih ((x,v)::seen) _ tail
      intro y w m
      rcases List.mem_cons.mp m with eq | later
      · cases eq; exact right
      · exact old y w later
    | some first =>
      have left := old x first (lookup_member h)
      simpa [comparisons,h,agrees,left,right] using ih seen old tail

/-- The mask check plus all first-occurrence equalities accepts exactly
the inputs accepted by the independent operational pattern matcher. -/
theorem match_iff (sort : String → String) {p : Pattern} {s} (firstOrder : shape p = some s) (t : Pattern) :
    (∃ b, b ∈ matchPattern p t) ↔ ∃ rs, captures p t = some rs ∧ agrees (comparisons sort rs []).work = true := by
  constructor
  · rintro ⟨b,hit⟩
    obtain ⟨xs,read⟩ := Option.isSome_iff_exists.mp (captures_filled b p firstOrder)
    have ⟨ok,_⟩ := captured_fill _ _ read
    have restore := MatchSpec.matchPattern_correct hit ok
    rw [restore] at read
    exact ⟨xs,read,comparisons_pass sort xs [] _ (by simp [BindingsValued]) (((captured_fill p t read).2 b).mp restore)⟩
  · rintro ⟨rs,read,pass⟩
    obtain ⟨ok,fill⟩ := captured_fill _ _ read
    have restore := (fill _).mpr (comparisons_fills sort rs [] pass)
    obtain ⟨b,hit,_⟩ := matchPattern_applyBindings_complete (bs := (comparisons sort rs []).bindings) ok
    exact ⟨b,restore ▸ hit⟩

def fillReads (env : Bindings) (rs : Bindings) := rs.map fun (name,v) => (name,applyBindings env v)
private theorem fillReads_cons (b : Bindings) (x : String) (v : Pattern) (seen : Bindings) :
    fillReads b ((x,v)::seen) = (x,applyBindings b v)::fillReads b seen := rfl
def fillWork (env : Bindings) (w : Work) := w.map fun p => {p with left := applyBindings env p.left, right := applyBindings env p.right}

mutual
theorem captures_subst (env : Bindings) : ∀ (p u : Pattern) {rs}, captures p u = some rs →
    captures p (applyBindings env u) = some (fillReads env rs)
  | .fvar x,u,_,h => by cases h; rfl
  | .apply c ps,.apply d us,rs,h => by
    rw [captures] at h
    split at h <;> try contradiction
    rename_i same
    rw [applyBindings.eq_def]
    change (if c == d then captureArgs ps (us.map (applyBindings env)) else none) = _
    simp only [same,ite_true]
    exact args_subst env ps us h
  | .apply ..,.bvar _,_,h | .apply ..,.fvar _,_,h | .apply ..,.lambda ..,_,h
    | .apply ..,.multiLambda ..,_,h | .apply ..,.subst ..,_,h | .apply ..,.collection ..,_,h
    | .bvar _,_,_,h | .lambda ..,_,_,h | .multiLambda ..,_,_,h | .subst ..,_,_,h
    | .collection ..,_,_,h => by cases h
theorem args_subst (env : Bindings) : ∀ (ps us : List Pattern) {rs}, captureArgs ps us = some rs →
    captureArgs ps (us.map (applyBindings env)) = some (fillReads env rs)
  | [],[],_,h => by cases h; rfl
  | [],_::_,_,h | _::_,[],_,h => by cases h
  | p::ps,u::us,rs,h => by
    obtain ⟨a,one,r⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,rest,e⟩ := Option.bind_eq_some_iff.mp r
    cases e
    simp [captureArgs,captures_subst env p u one,args_subst env ps us rest,fillReads,pure]
end

private theorem lookup_reads (b seen : Bindings) (x : String) :
    Bindings.lookup (fillReads b seen) x = (seen.lookup x).map (applyBindings b) := by
  induction seen with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨y,z⟩ := a
    change Bindings.lookup ((y,applyBindings b z)::fillReads b rs) x = _
    simp only [lookup_cons]; by_cases eq : y = x <;> simp [eq,ih]

theorem comparisons_subst (sort) (b rs seen : Bindings) :
    (comparisons sort (fillReads b rs) (fillReads b seen)).work = fillWork b (comparisons sort rs seen).work := by
  induction rs generalizing seen with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨x,v⟩ := a
    change (comparisons sort ((x,applyBindings b v)::fillReads b rs) (fillReads b seen)).work = _
    cases h : seen.lookup x with
    | none => simpa only [comparisons,lookup_reads,h,Option.map_none,fillReads_cons] using ih ((x,v)::seen)
    | some first => simp only [comparisons,lookup_reads,h,Option.map_some,fillWork,List.map_cons,ih]

def SortedReads (sig : Signature) (sort : String → String) (rs : Bindings) :=
  ∀ x v, (x,v) ∈ rs → Object sig (sort x) v

theorem work_typed {sig sort} (rs seen : Bindings) (a : SortedReads sig sort rs) (b : SortedReads sig sort seen) :
    Well sig (comparisons sort rs seen).work := by
  induction rs generalizing seen with
  | nil => simp [Well,comparisons]
  | cons entry rs ih =>
    obtain ⟨x,v⟩ := entry
    have tail : SortedReads sig sort rs := fun y w m => a y w (List.mem_cons_of_mem _ m)
    have val := a x v List.mem_cons_self
    cases h : seen.lookup x with
    | none =>
      simp only [comparisons,h]
      apply ih _ tail
      intro y w m
      rcases List.mem_cons.mp m with eq | later
      · cases eq; exact val
      · exact b y w later
    | some first =>
      simp only [comparisons,h]
      intro e mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨b x first (lookup_member h),val⟩
      · exact ih seen tail b e later

mutual
theorem captures_fits : ∀ (p t : Pattern) {s rs}, shape p = some s → captures p t = some rs →
    LinearRootPatterns.fits s t = true
  | .fvar _,_,_,_,sh,_ => by cases sh; rfl
  | .apply c ps,.apply d ts,s,rs,sh,read => by
    obtain ⟨ss,shapeArgs,e⟩ := Option.bind_eq_some_iff.mp sh
    cases e
    rw [captures] at read
    split at read <;> try contradiction
    rename_i same
    obtain rfl := beq_iff_eq.mp same
    exact (Control.Shape.fits_con (V := Control.TermView.ofPattern)).mpr ⟨ts,rfl,captured_args_fit ps ts shapeArgs read⟩
  | .apply ..,.bvar _,_,_,_,h | .apply ..,.fvar _,_,_,_,h | .apply ..,.lambda ..,_,_,_,h
    | .apply ..,.multiLambda ..,_,_,_,h | .apply ..,.subst ..,_,_,_,h | .apply ..,.collection ..,_,_,_,h
    | .bvar _,_,_,_,_,h | .lambda ..,_,_,_,_,h | .multiLambda ..,_,_,_,_,h | .subst ..,_,_,_,_,h
    | .collection ..,_,_,_,_,h => by cases h
theorem captured_args_fit : ∀ (ps ts : List Pattern) {ss rs}, shapes ps = some ss → captureArgs ps ts = some rs →
    LinearRootPatterns.fitsArgs ss ts = true
  | [],[],_,_,sh,_ => by cases sh; rfl
  | [],_::_,_,_,_,read | _::_,[],_,_,_,read => by cases read
  | p::ps,t::ts,_,_,sh,read => by
    obtain ⟨h,head,tail⟩ := Option.bind_eq_some_iff.mp sh
    obtain ⟨ss,rest,e⟩ := Option.bind_eq_some_iff.mp tail
    cases e
    obtain ⟨a,one,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨b,other,_⟩ := Option.bind_eq_some_iff.mp more
    exact Bool.and_eq_true_iff.mpr ⟨captures_fits p t head one,captured_args_fit ps ts rest other⟩
end


mutual
/-- Sort each metavariable occurrence at its authored position. -/
def sortedPattern (sig : Signature) (sort : String → String) (s : String) : Pattern → Bool
  | .fvar x => sort x == s
  | .apply h ps => (sig h).any fun (owner,ss) => owner == s && sortedArgs sig sort ss ps
  | _ => false
def sortedArgs (sig : Signature) (sort : String → String) : List String → List Pattern → Bool
  | [],[] => true
  | s::ss,p::ps => sortedPattern sig sort s p && sortedArgs sig sort ss ps
  | _,_ => false
end

mutual
theorem typed_captures {sig sort} : ∀ (p : Pattern) {s t rs}, sortedPattern sig sort s p = true →
    Object sig s t → captures p t = some rs → SortedReads sig sort rs
  | .fvar x,s,t,_,checked,typed,read => by
    cases read
    intro y v m
    cases List.mem_singleton.mp m
    have same : sort x = s := eq_of_beq checked
    simpa [same] using typed
  | .apply c ps,_,_,_,checked,typed,read => by
    cases typed with
    | @app d s ss ts decl children =>
      rw [captures] at read
      split at read <;> try contradiction
      rename_i eq
      obtain rfl := beq_iff_eq.mp eq
      simp only [sortedPattern,decl,Option.any_some,beq_self_eq_true,Bool.true_and] at checked
      exact typed_args ps checked children read
  | .bvar _,_,_,_,checked,_,_ | .lambda ..,_,_,_,checked,_,_ | .multiLambda ..,_,_,_,checked,_,_
    | .subst ..,_,_,_,checked,_,_ | .collection ..,_,_,_,checked,_,_ => by contradiction
theorem typed_args {sig sort} : ∀ (ps : List Pattern) {ss ts rs}, sortedArgs sig sort ss ps = true →
    Objects sig ss ts → captureArgs ps ts = some rs → SortedReads sig sort rs
  | [],_,_,_,_,typed,read => by cases typed <;> cases read; simp [SortedReads]
  | p::ps,_,_,_,checked,typed,read => by
    cases typed with
    | nil => cases read
    | cons obj children =>
      obtain ⟨a,one,r⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b,rest,e⟩ := Option.bind_eq_some_iff.mp r
      cases e
      obtain ⟨hd,tl⟩ := Bool.and_eq_true_iff.mp checked
      intro x v m
      rcases List.mem_append.mp m with first | later
      · exact typed_captures p hd obj one x v first
      · exact typed_args ps tl children rest x v later
end

mutual
/-- Constructor heads and variable positions retained after linearization. -/
def skeleton : Pattern → Pattern
  | .fvar _ => .fvar ""
  | .apply h ps => .apply h (skeletons ps)
  | other => other
def skeletons : List Pattern → List Pattern
  | [] => []
  | p::ps => skeleton p :: skeletons ps
end

mutual
theorem shape_skeleton : ∀ p : Pattern, shape (skeleton p) = shape p
  | .apply c ps => by simp [skeleton,shape,shapes_skeleton ps]
  | .fvar _ | .bvar _ | .lambda .. | .multiLambda .. | .subst .. | .collection .. => rfl
theorem shapes_skeleton : ∀ ps : List Pattern, shapes (skeletons ps) = shapes ps
  | [] => rfl
  | p::ps => by simp [skeletons,shapes,shape_skeleton p,shapes_skeleton ps]
end


end Mettapedia.GSLT.Compilation.ConstructorEquality
