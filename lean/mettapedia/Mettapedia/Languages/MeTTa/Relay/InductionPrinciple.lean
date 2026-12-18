module

public import Mettapedia.Languages.MeTTa.Relay.InductionArticle
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyHypotheses

/-!
# The induction principle of a declared family

Keep the parameters outside the motive. A case receives the ordinary
constructor fields before the induction hypotheses. Each hypothesis
uses the indices of its own child, not the indices of the parent.
No elimination constant is postulated here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.InductionPrinciple

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open InductionArticle

variable {n m : Nat}

def next (t : Term n) : Term (n+1) := .app (rename wk t) (.var 0)

def domains (xs : List (Term n)) (t : Term n) : Term n :=
  xs.foldr (fun A B => .pi A (rename wk B)) t

def specialize : Term n → List (Term n) → Option (Term n)
  | t, [] => some t
  | .pi _ t, a::xs => specialize (inst0 a t) xs
  | _, _::_ => none

def overIndices (level : Nat) :
    {n : Nat} → Term n → Term n → Option (Term n) → Option (Term n)
  | _, .pi a b, head, f =>
    (overIndices level b (next head) (f.map next)).map (.pi a)
  | _, .head _, head, f =>
    some (.pi head (match f with
      | none => .head level
      | some p => next p))
  | _, _, _, _ => none

/-- Hypotheses already collected live in the current telescope of
fields. A later field can depend on an earlier one, not on its IH. -/
def branch (d : Article) : List Shape → {n : Nat} →
    Term n → Term n → Term n → List (Term n) → Option (Term n)
  | [],_,target,ctor,motive,hs =>
      (atChild d.name d.params motive target ctor).map (domains hs)
  | q::qs,_,.pi a b,ctor,motive,hs =>
      let extra := bundle d.name d.params .hypothesis q (rename wk a) (.var 0) (rename wk motive)
      if extra.isSome = q.needed then
        (branch d qs b (next ctor) (rename wk motive)
          (hs.map (rename wk) ++ extra.toList)).map (.pi a)
      else none
  | _::_,_,_,_,_,_ => none

def method (d : Article) (args : List (Term n)) (motive : Term n) (e : Entry) :
    Option (Term n) := do
  let t ← specialize (liftClosed e.body) args
  branch d e.printed t (applyArgs (.const e.label) args) motive []

def principleAux (d : Article) (level : Nat) :
    Nat → {n : Nat} → Term n → List (Term n) → Option (Term n)
  | p+1,_,.pi a b,args => do
      let tail ← principleAux d level p b (args.map (rename wk) ++ [.var 0])
      return .pi a tail
  | 0,_,indices,args => do
      let family := applyArgs (.const d.name) args
      let motive ← overIndices level indices family none
      let cases ← d.constructors.mapM (method d (args.map (rename wk)) (.var 0))
      let result ← overIndices level (rename wk indices) (rename wk family) (some (.var 0))
      return .pi motive (domains cases result)
  | _+1,_,_,_ => none

def principle (d : Article) (level : Nat) := principleAux d level d.params d.kind []

/-- A constructor body after its parameters have been supplied.
In contrast to a new positivity scan, this allows parameters containing
the family itself. -/
inductive Opened (name : DeclName) (width : Nat) :
    List Shape → {n : Nat} → Term n → Prop where
  | target {n : Nat} (args : List (Term n)) :
      args.length = width → Opened name width [] (applyArgs (.const name) args)
  | field {n : Nat} {q : Shape} {qs : List Shape} {a : Term n} {b : Term (n+1)} :
      Fits name width q a → Opened name width qs b → Opened name width (q::qs) (.pi a b)

variable {name : DeclName} {width p : Nat} {qs : List Shape} {body : Term n}

theorem Opened.of_decl (ok : Telescope name width p body qs) : Opened name width qs body := by
  induction ok with
  | target h => cases h; exact .target _ (by assumption)
  | field plan _ ih => exact .field (plan.fits ..) ih

theorem Opened.substitute (ok : Opened name width qs body) (θ : Sub Nat n m) :
    Opened name width qs (subst θ body) := by
  induction ok generalizing m with
  | target args count =>
    rw [subst_applyArgs]
    exact .target _ (by simpa using count)
  | field fit _ ih => exact .field (fit.substitute ..) (ih (liftSub θ))

theorem Opened.supply (args : List (Term n))
    (ok : Opened name width (List.replicate args.length .data ++ qs) body) :
    ∃ t, specialize body args = some t ∧ Opened name width qs t := by
  induction args generalizing body with
  | nil => exact ⟨_,rfl,ok⟩
  | cons a xs ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append] at ok
    cases ok with
    | field _ rest =>
      rw [specialize]
      exact ih (rest.substitute (subst0 a))

theorem domains_subst (hs : List (Term n)) (t : Term n) (θ : Sub Nat n m) :
    subst θ (domains hs t) = domains (hs.map (subst θ)) (subst θ t) := by
  induction hs <;> simp_all [domains,subst]

theorem next_subst (x : Term n) (θ : Sub Nat n m) :
    subst (liftSub θ) (next x) = next (subst θ x) := by simp [next,subst]

variable {d : Article}

/-- No well-shaped opened constructor is lost during generation. -/
theorem branch_some (ok : Opened d.name width qs body) (ctor motive : Term n)
    (hs : List (Term n)) : (branch d qs body ctor motive hs).isSome := by
  induction ok with
  | target args count =>
    rw [branch,atChild_apply]
    rfl
  | @field n q qs a b fits rest ih =>
    have lifted : Fits d.name width q (rename wk a) := by
      simpa using fits.substitute d.name width (renSub wk)
    have e := bundle_some d.name d.params .hypothesis lifted (.var 0) (rename wk motive)
    simp [branch,e,ih]

theorem methods_some (ok : Valid d) {args : List (Term n)} (count : args.length = d.params)
    (motive : Term n) :
    (d.constructors.mapM (method d args motive)).isSome := by
  obtain ⟨w,_,_,_,_,entries⟩ := ok
  have yes (e : Entry) (he : e ∈ d.constructors) : (method d args motive e).isSome := by
    have raw := Opened.of_decl (entries e he).2
    have lifted : Opened d.name w (List.replicate args.length .data ++ e.printed)
        (liftClosed e.body : Term n) := by
      rw [count]
      simpa only [subst_renSub, liftClosed] using
        raw.substitute (renSub (Fin.elim0 : Ren 0 n))
    obtain ⟨t,found,ready⟩ := lifted.supply args
    simpa [method,found] using branch_some (d := d) ready
      (applyArgs (.const e.label) args) motive []
  suffices all : ∀ es : List Entry, (∀ e ∈ es, e ∈ d.constructors) →
      (es.mapM (method d args motive)).isSome = true from all _ (by simp)
  intro es
  induction es with
  | nil => intro; rfl
  | cons e es ih =>
    intro h
    obtain ⟨_,first⟩ := Option.isSome_iff_exists.mp (yes e (h e (.head _)))
    obtain ⟨_,rest⟩ := Option.isSome_iff_exists.mp (ih (fun x hx => h x (.tail e hx)))
    simp [List.mapM_cons,first,rest]

theorem arity_move (x : Term n) (ρ : Ren n m) : arity (rename ρ x) = arity x := by
  induction x generalizing m <;> simp_all [arity,rename]

theorem overIndices_some (level : Nat) (x : Term n) (h : arity x = some width)
    (F : Term n) (motive : Option (Term n)) : (overIndices level x F motive).isSome := by
  induction x generalizing width <;> simp [arity,Option.map_eq_some_iff] at h
  · rfl
  · obtain ⟨_,count,_⟩ := h
    rw [overIndices,Option.isSome_map]
    solve_by_elim

theorem generate (ok : Valid d) (level : Nat) : (principle d level).isSome := by
  have shape := ok
  obtain ⟨w,measured,le,_,_,_⟩ := shape
  suffices general : ∀ (k n w : Nat) (x : Term n) (as : List (Term n)),
      arity x = some w → k ≤ w → as.length + k = d.params →
      (principleAux d level k x as).isSome = true from
    general _ _ _ d.kind [] measured le (by simp)
  intro k
  induction k with
  | zero =>
    intro n w x as hx _ count
    have e := methods_some ok (args := as.map (rename wk)) (by simpa using count) (.var 0)
    obtain ⟨_,methods⟩ := Option.isSome_iff_exists.mp e
    let F := applyArgs (.const d.name) as
    obtain ⟨_,motive⟩ := Option.isSome_iff_exists.mp (overIndices_some level x hx F none)
    obtain ⟨_,result⟩ := Option.isSome_iff_exists.mp (overIndices_some level (rename wk x)
      ((arity_move x wk).trans hx) (rename wk F) (some (.var 0)))
    unfold F at motive result
    simp only [principleAux,methods,motive,result]
    rfl
  | succ k ih =>
    intro n w x as hx le count
    cases x <;> simp [arity,Option.map_eq_some_iff] at hx
    · omega
    · obtain ⟨_,h,rfl⟩ := hx
      obtain ⟨_,result⟩ := Option.isSome_iff_exists.mp
        (ih _ _ _ (as.map (rename wk) ++ [.var 0]) h (by omega) (by simp; omega))
      simp [principleAux,result]

/-! The declaration fixes case order, but the programmer may supply
the named methods in any order. Keep the actual bodies attached. -/

variable {V : Type}

def pick (label : DeclName) : List (DeclName × V) → Option (V × List (DeclName × V))
  | [] => none
  | (key,v)::vs =>
    if label = key then some (v,vs)
    else (pick label vs).map (fun p => (p.1,(key,v)::p.2))

def arrange : List DeclName → List (DeclName × V) → Option (List V)
  | [], [] => some []
  | [], _::_ => none
  | key::ks, cases => do
    let (b,rest) ← pick key cases
    return b :: (← arrange ks rest)

theorem pick_perm {key : DeclName} {cases rest : List (DeclName × V)} {v : V}
    (found : pick key cases = some (v,rest)) : ((key,v)::rest).Perm cases := by
  induction cases generalizing rest with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨k,w⟩ := x
    rw [pick] at found
    split at found
    · simp_all
    · obtain ⟨⟨b,cs⟩,ok,h⟩ := Option.map_eq_some_iff.mp found
      cases h
      exact (List.Perm.swap _ _ _).trans ((ih ok).cons _)

theorem can_pick {key : DeclName} {cases : List (DeclName × V)}
    (present : key ∈ cases.map Prod.fst) : (pick key cases).isSome := by
  induction cases with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨k,w⟩ := x
    by_cases h : key = k <;> simp_all [pick]
    obtain ⟨_,hv⟩ := present
    exact ih _ hv

theorem arrange_perm {ks : List DeclName} {cases : List (DeclName × V)} {vs : List V}
    (ordered : arrange ks cases = some vs) :
    ks.length = vs.length ∧ (ks.zip vs).Perm cases := by
  induction ks generalizing cases vs with
  | nil => cases cases <;> simp_all [arrange]
  | cons k ks ih =>
    simp [arrange, Option.bind_eq_some_iff] at ordered
    obtain ⟨v,r,first,tail,ok,rfl⟩ := ordered
    obtain ⟨count,all⟩ := ih ok
    exact ⟨congrArg Nat.succ count, (all.cons _).trans (pick_perm first)⟩

theorem coverage (ks : List DeclName) (rows : List (DeclName × V)) :
    (arrange ks rows).isSome = true ↔ ks.Perm (rows.map Prod.fst) := by
  induction ks generalizing rows with
  | nil => cases rows <;> simp [arrange]
  | cons k ks ih =>
    cases h : pick k rows with
    | none =>
      rw [arrange,h]
      refine iff_of_false (by intro e; exact Bool.false_ne_true e) fun bad => ?_
      have e := can_pick (bad.mem_iff.mp (.head _))
      simp [h] at e
    | some p =>
      obtain ⟨x,rest⟩ := p
      have move : (k :: rest.map Prod.fst).Perm (rows.map Prod.fst) :=
        (pick_perm h).map Prod.fst
      rw [arrange,h]
      have e : (do
          let (b,ys) ← some (x, rest)
          return b :: (← arrange ks ys)).isSome = (arrange ks rest).isSome := by
        simp
        cases arrange ks rest <;> rfl
      rw [e,ih]
      exact ⟨fun ok => (ok.cons k).trans move,fun ok => (ok.trans move.symm).cons_inv⟩

end Mettapedia.Languages.MeTTa.Relay.InductionPrinciple
