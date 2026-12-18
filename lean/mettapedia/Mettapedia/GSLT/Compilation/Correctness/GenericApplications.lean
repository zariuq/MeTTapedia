module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.GenericApplications
public import Mettapedia.GSLT.Compilation.Correctness.CoherentReplacementSourceEntries

/-!
# Generic checks in the actual module evaluator

Every selected theory, including a qualified import, is declared over
an earlier lexical scope. Ordinary evaluation and private parameter
inspection use independent counters. A child opening completes before
the next one starts, and the formal itself receives the next fresh stamp.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.GenericApplications

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Generic (Environment Declared Arguments Opened)
open CoherentInterpretations.ReplacementSource (Returns next loop done error)

variable {policy : ApplicationPolicy} {ts : Environment} {owner : String} {row : Theory}
  {c : Closure} {i j k : Nat} {v : Value} {vs : List Value}

def Prepared (policy : ApplicationPolicy) (ts : Environment) :=
  ∀ e ∈ ts, Declared policy e.2

theorem prepared (library : List (String × ModuleData)) (fuel : Nat) (m : ModuleData) :
    Returns (theoriesOf library fuel m policy) (Prepared policy) := by
  induction fuel generalizing m with
  | zero => exact error _
  | succ n ih =>
    rw [theoriesOf]
    refine next (P := Prepared policy) ?_ ?_
    · refine loop (P := Prepared policy) (x := []) (fun _ h => nomatch h) m.imports ?_
      intro imported scope prior
      split
      · rename_i dep found
        refine next (ih dep.2) fun more hm => done ?_
        intro p hp
        rcases List.mem_append.mp hp with here | there
        · exact prior _ here
        · obtain ⟨e,he,rfl⟩ := List.mem_map.mp there
          exact hm e (List.mem_filter.mp he).1
      · exact error _
    · intro init valid
      refine next (P := Prepared policy) (loop valid m.theories ?_) fun _ ok => done ok
      intro t scope prior
      refine next (P := Declared policy) (fun made h => .make prior h) fun c hc => done ?_
      intro p hp
      rcases List.mem_append.mp hp with here | there
      · exact prior _ here
      · obtain rfl := List.mem_singleton.mp there
        exact hc

theorem declared {s : Scope} {path : Path} (ready : Prepared policy s.theories)
    (found : lookupTheory s path = .ok c) : Declared policy c := by
  unfold lookupTheory at found
  split at found
  · rename_i item ok
    cases found
    exact ready _ (List.mem_of_find?_eq_some ok)
  · contradiction

private theorem sequence {α β : Type} {a : M α} {b : α → M β} {y : β}
    (ok : (a >>= b) i = .ok (y,k)) : ∃ x j, a i = .ok (x,j) ∧ b x j = .ok (y,k) := by
  obtain ⟨⟨x,j⟩,first,last⟩ := Except.bind_eq_ok
    (step := a i) (next := fun q => b q.1 q.2) ok
  exact ⟨x,j,first,last⟩

private theorem lifted {α : Type} {m : Except Error α} {a : α}
    (seen : LanguageDef.ModuleSource.liftExcept m i = .ok (a,k)) :
    m = .ok a ∧ i = k := by
  cases m with
  | error _ => cases seen
  | ok x => cases seen; exact ⟨rfl,rfl⟩

def Fits (policy : ApplicationPolicy) (owner : String) (x : (String × Closure) × Value) :=
  admitArgument policy owner x.1.1 x.1.2 x.2 = .ok ()

theorem guards (ps : List ((String × Closure) × Value)) {u}
    (checked : (forIn ps PUnit.unit fun x _ => do
      LanguageDef.ModuleSource.liftExcept (admitArgument policy owner x.1.1 x.1.2 x.2)
      pure (ForInStep.yield PUnit.unit) : M PUnit) i = .ok (u,k)) : i = k ∧ ∀ x ∈ ps, Fits policy owner x := by
  induction ps generalizing i u with
  | nil => cases checked; exact ⟨rfl,fun _ h => nomatch h⟩
  | cons p ps ih =>
    rw [List.forIn_cons] at checked
    obtain ⟨_,_,first,rest⟩ := sequence checked
    obtain ⟨⟨⟩,_,passed,tail⟩ := sequence first
    obtain ⟨seen,rfl⟩ := lifted passed
    cases tail
    obtain ⟨rfl,all⟩ := ih rest
    exact ⟨rfl,List.forall_mem_cons.mpr ⟨seen,all⟩⟩

theorem invoked (made : LanguageDef.ModuleSource.closure ts owner row policy = .ok c)
    (run : c.run vs i = .ok (v,k)) :
    ∃ xs b, row.params.mapM (Generic.resolve ts) = .ok xs ∧ vs.length = xs.length ∧
      (∀ arg ∈ xs.zip vs, Fits policy owner arg) ∧
      evalExpr ⟨ts,(xs.map Prod.fst).zip vs⟩ i row.body (i+1) = .ok (b,k) ∧
      v = {b with instanceOf := (owner :: b.instanceOf).eraseDups} := by
  unfold LanguageDef.ModuleSource.closure at made
  obtain ⟨xs,found,record⟩ := Except.bind_eq_ok made
  cases record
  dsimp only at run
  split at run
  · cases run
  · rename_i count
    obtain ⟨_,_,checks,rest⟩ := sequence run
    obtain ⟨rfl,all⟩ := guards _ checks
    obtain ⟨_,_,stamp,rest⟩ := sequence rest
    cases stamp
    obtain ⟨b,_,body,last⟩ := sequence rest
    cases last
    exact ⟨xs,b,found,not_ne_iff.mp count,all,body,rfl⟩

def Advances (c : Closure) :=
  ∀ {vs i v k}, c.run vs i = .ok (v,k) → i < k

mutual
theorem expression {i k : Nat} {v : Value} (s : Scope) (inst : Nat) (e : Expr)
    (ready : ∀ t ∈ s.theories, Advances t.2) (run : evalExpr s inst e i = .ok (v,k)) : i ≤ k := by
  cases e with
  | ref name =>
    rw [evalExpr] at run
    cases found : s.values.find? (·.1 == name) <;> rw [found] at run <;> cases run
    exact le_rfl
  | apply =>
    rw [evalExpr] at run
    obtain ⟨_,_,lookup,rest⟩ := sequence run
    obtain ⟨called,rfl⟩ := lifted lookup
    obtain ⟨_,_,params,acted⟩ := sequence rest
    unfold lookupTheory at called
    split at called
    · rename_i item h
      cases called
      exact (arguments _ _ _ ready params).trans
        (Nat.le_of_lt (ready _ (List.mem_of_find?_eq_some h) acted))
    · contradiction
  | join =>
    rw [evalExpr] at run
    obtain ⟨_,_,first,rest⟩ := sequence run
    obtain ⟨_,_,second,done⟩ := sequence rest
    exact ((expression _ _ _ ready first).trans (expression _ _ _ ready second)).trans_eq
      (lifted done).2
  | letIn label value body =>
    rw [evalExpr] at run
    obtain ⟨x,_,first,last⟩ := sequence run
    exact (expression _ _ _ ready first).trans
      (expression {s with values := (label,x) :: s.values} inst body ready last)
  | extend base blocks =>
    cases base with
    | none =>
      rw [evalExpr] at run
      obtain ⟨_,_,first,last⟩ := sequence run
      cases first
      exact le_of_eq (lifted last).2
    | some e =>
      rw [evalExpr] at run
      obtain ⟨_,_,first,last⟩ := sequence run
      exact (expression _ _ _ ready first).trans_eq (lifted last).2
termination_by sizeOf e

theorem arguments {i k : Nat} {vs : List Value} (s : Scope) (inst : Nat) (es : List Expr)
    (ready : ∀ t ∈ s.theories, Advances t.2) (run : evalList s inst es i = .ok (vs,k)) : i ≤ k := by
  cases es with
  | nil => rw [evalList] at run; cases run; exact le_rfl
  | cons e es =>
    rw [evalList] at run
    obtain ⟨_,_,first,rest⟩ := sequence run
    obtain ⟨_,_,second,done⟩ := sequence rest
    cases done
    exact (expression _ _ _ ready first).trans (arguments _ _ _ ready second)
termination_by sizeOf es
end

theorem advances (authored : Declared policy c) : Advances c := by
  induction authored with
  | make _ made ih =>
    intro vs i v k run
    obtain ⟨_,_,_,_,_,body,_⟩ := invoked made run
    exact expression _ _ _ ih body

/-- Each opened argument inhabits the declaration of its own formal,
including when two parameters refer to the same theory. -/
theorem parameters {xs : Generic.Parameters} (ready : Prepared policy ts)
    (found : row.params.mapM (Generic.resolve ts) = .ok xs) :
    ∀ x ∈ xs, Declared policy x.2 := by
  intro target h
  obtain ⟨p,_,ok⟩ := Mettapedia.Data.List.mapM_success_origin _ _ _ found target h
  obtain ⟨_,lookup,eq⟩ := Except.bind_eq_ok ok
  cases eq
  exact declared (s := {theories := ts}) ready lookup

private theorem spent {xs : Generic.Parameters}
    (progress : ∀ t ∈ xs, ∀ {i v k}, t.2.generic i = .ok (v,k) → i < k)
    (ok : Generic.inputs xs i = .ok (vs,k)) : i + xs.length ≤ k := by
  induction xs generalizing i vs with
  | nil =>
    change Except.ok ([],i) = Except.ok (vs,k) at ok
    cases ok
    exact le_rfl
  | cons pair tail ih =>
    obtain ⟨name,target⟩ := pair
    obtain ⟨value,j,rest,first,later,_⟩ := Generic.inputs_cons.mp ok
    have advance := progress _ List.mem_cons_self first
    have others := ih (fun x mem => progress x (List.mem_cons_of_mem _ mem)) later
    rw [List.length_cons]
    omega

theorem private_supply (authored : Declared policy c)
    (run : c.generic i = .ok (v,k)) : i + c.params.length < k := by
  induction authored generalizing i v k with
  | make prior made ih =>
    obtain ⟨xs,found,_,captured⟩ := Generic.resolved made
    obtain ⟨args,j,inputs,call⟩ := (Generic.opening made found).mp run
    have before : i + xs.length ≤ j := by
      refine spent ?_ inputs
      intro target h n a m chosen
      obtain ⟨p,_,resolved⟩ := Mettapedia.Data.List.mapM_success_origin _ _ _ found target h
      obtain ⟨_,looked,eq⟩ := Except.bind_eq_ok resolved
      cases eq
      unfold lookupTheory at looked
      split at looked
      · rename_i item ok
        cases looked
        exact lt_of_le_of_lt (Nat.le_add_right _ _)
          (ih item (List.mem_of_find?_eq_some ok) chosen)
      · contradiction
    simp only [Closure.params,captured,Generic.capture,List.length_map]
    exact lt_of_le_of_lt before (advances (.make prior made) call)

def Admissible (policy : ApplicationPolicy) (x : (String × Closure) × Value) :=
  x.1.2.name ∈ x.2.instanceOf ∨ ∃ required last,
    Opened policy x.1.2 0 required last ∧ x.1.2.params.length < last ∧
    StaticApplication.Satisfies policy x.1.2.name required x.2

theorem fits_iff {x : (String × Closure) × Value} (authored : Declared policy x.1.2) :
    Fits policy owner x ↔ Admissible policy x := by
  rw [Fits,Generic.admitted authored,Admissible]
  apply or_congr_right
  constructor
  · rintro ⟨required,last,opened,accepted⟩
    exact ⟨required,last,opened,by simpa using private_supply authored opened.evaluated,accepted⟩
  · rintro ⟨required,last,opened,_,accepted⟩
    exact ⟨required,last,opened,accepted⟩

private theorem licensed (ps : List ((String × Closure) × Value))
    (ok : ∀ x ∈ ps, Fits policy owner x) (n : Nat) :
    (forIn ps PUnit.unit fun x _ => do
      LanguageDef.ModuleSource.liftExcept (admitArgument policy owner x.1.1 x.1.2 x.2)
      pure (ForInStep.yield PUnit.unit) : M PUnit) n = .ok (PUnit.unit,n) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp ok
    unfold Fits at first
    rw [List.forIn_cons,first]
    exact ih tail

/-- The receiving body sees the actual arguments, and starts at the
counter following their evaluation, even after generic checks. -/
theorem run_iff {xs : Generic.Parameters}
    (prior : Prepared policy ts)
    (made : LanguageDef.ModuleSource.closure ts owner row policy = .ok c)
    (found : row.params.mapM (Generic.resolve ts) = .ok xs) :
    c.run vs i = .ok (v,k) ↔
      vs.length = xs.length ∧ (∀ arg ∈ xs.zip vs, Admissible policy arg) ∧
      ∃ b, evalExpr ⟨ts,(xs.map Prod.fst).zip vs⟩ i row.body (i+1) = .ok (b,k) ∧
        v = {b with instanceOf := (owner :: b.instanceOf).eraseDups} := by
  have fit (arg : (String × Closure) × Value) (h : arg ∈ xs.zip vs) :
      Fits policy owner arg ↔ Admissible policy arg :=
    fits_iff (parameters prior found _ (List.of_mem_zip h).1)
  constructor
  · intro run
    obtain ⟨ys,b,seen,size,allowed,body,published⟩ := invoked made run
    cases Except.ok.inj (found.symm.trans seen)
    exact ⟨size,fun x mem => (fit x mem).mp (allowed x mem),b,body,published⟩
  · rintro ⟨size,allowed,b,body,rfl⟩
    have verified := licensed (xs.zip vs) (fun x mem => (fit x mem).mpr (allowed x mem)) i
    unfold LanguageDef.ModuleSource.closure at made
    obtain ⟨ys,seen,record⟩ := Except.bind_eq_ok made
    cases Except.ok.inj (found.symm.trans seen)
    cases record
    dsimp only
    split
    · contradiction
    · dsimp only [bind,pure] at verified
      simp only [bind,StateT.bind,verified,Except.bind,fresh,modifyGet,MonadStateOf.modifyGet,
        StateT.modifyGet,pure,StateT.pure,Except.pure,body]

/-- Open a selected application into its evaluated arguments, lexical
declarations, successful structural checks, and actual body. -/
def Application (policy : ApplicationPolicy) (s : Scope) (inst : Nat) (path : Path)
    (es : List Expr) (i : Nat) (v : Value) (k : Nat) :=
  ∃ (made : Closure) (ts : Environment) (row : Theory) (xs : Generic.Parameters)
      (vs : List Value) (j : Nat) (body : Value),
    lookupTheory s path = .ok made ∧ Prepared policy ts ∧
    LanguageDef.ModuleSource.closure ts made.name row policy = .ok made ∧
    row.params.mapM (Generic.resolve ts) = .ok xs ∧
    evalList s inst es i = .ok (vs,j) ∧ vs.length = xs.length ∧
    (∀ arg ∈ xs.zip vs, Admissible policy arg) ∧
    evalExpr ⟨ts,(xs.map Prod.fst).zip vs⟩ j row.body (j+1) = .ok (body,k) ∧
    v = {body with instanceOf := (made.name :: body.instanceOf).eraseDups}

theorem application_iff (s : Scope) (inst : Nat) (path : Path) (es : List Expr)
    (ready : Prepared policy s.theories) :
    evalExpr s inst (.apply path es) i = .ok (v,k) ↔ Application policy s inst path es i v k := by
  rw [evalExpr]
  constructor
  · intro run
    obtain ⟨made,_,resolved,rest⟩ := sequence run
    obtain ⟨lookup,rfl⟩ := lifted resolved
    obtain ⟨actual,j,evaluated,used⟩ := sequence rest
    cases declared ready lookup with
    | make prior created =>
      obtain ⟨xs,found,name,_⟩ := Generic.resolved created
      obtain ⟨length,guards,b,body,seen⟩ := (run_iff prior created found).mp used
      cases name
      exact ⟨_,_,_,xs,actual,j,b,lookup,prior,created,found,evaluated,length,guards,body,seen⟩
  · rintro ⟨made,ts,row,xs,actual,j,b,lookup,prior,created,found,evaluated,size,guards,body,seen⟩
    have ran := (run_iff prior created found).mpr ⟨size,guards,b,body,seen⟩
    rw [lookup]
    change ((evalList s inst es i).bind fun result => made.run result.1 result.2) = _
    rw [evaluated]
    exact ran

theorem entry_iff (docs : ModuleGrammar.Files Document) (p : ApplicationPolicy)
    (e : ModuleGrammar.Entry) :
    ModuleGrammar.Entry.choose docs p = some e ↔ docs = e.files ∧
      ∃ path es scope made last,
        e.files.main.presentation.entry = some (path,es) ∧
        theoriesOf (ModuleGrammar.presentations e.files.library)
          ((ModuleGrammar.presentations e.files.library).length+1) e.files.main.presentation p =
          .ok scope ∧
        lookupTheory {theories := scope} path = .ok made ∧
        Application p {theories := scope} 0 path es 0 e.value last ∧ made.name = e.name := by
  rw [ModuleGrammar.Entry.choose_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨path,es,scope,made,last,selected,loaded,found,run,name⟩
    exact ⟨path,es,scope,made,last,selected,loaded,found,
      (application_iff _ _ _ _ (prepared _ _ _ _ loaded)).mp run,name⟩
  · rintro ⟨path,es,scope,made,last,selected,loaded,found,read,name⟩
    exact ⟨path,es,scope,made,last,selected,loaded,found,
      (application_iff _ _ _ _ (prepared _ _ _ _ loaded)).mpr read,name⟩

#print axioms private_supply
#print axioms run_iff
#print axioms application_iff
#print axioms entry_iff

#print axioms prepared
#print axioms guards
#print axioms invoked
#print axioms advances

end Mettapedia.GSLT.Compilation.Correctness.GenericApplications
