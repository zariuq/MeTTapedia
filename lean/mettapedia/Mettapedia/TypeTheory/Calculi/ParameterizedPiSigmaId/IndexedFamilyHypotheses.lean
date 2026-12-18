module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyTraversal

/-!
# Dependent hypotheses and recursive calls along positive paths

A method asks for an answer at each child. The same paths which specify
the type of that answer specify the call which supplies it. Ordinary data
contributes no argument, even after instantiation by a recursive type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths

variable {H : Type} {n m : Nat}

inductive Mode where
  | hypothesis
  | call

def Mode.abstract (mode : Mode) (A : Tm H n) (b : Tm H (n+1)) : Tm H n :=
  match mode with
  | .hypothesis => .pi A b
  | .call => .lam b

def Mode.collect (mode : Mode) : Option (Tm H n) → Option (Tm H n) → Option (Tm H n)
  | none, r => r
  | l, none => l
  | some x, some y =>
    match mode with
    | .hypothesis => some (.sigma x (rename wk y))
    | .call => some (.pair x y)

variable (name : DeclName) (params : Nat)

/-- Apply a motive (or a recursive function) to just the indices,
then to the actual child. -/
def atChild (f t v : Tm H n) : Option (Tm H n) := do
  let args ← spine name t []
  return .app (applyArgs f (args.drop params)) v

theorem atChild_apply (f v : Tm H n) (args : List (Tm H n)) :
    atChild name params f (applyArgs (.const name) args) v =
      some (.app (applyArgs f (args.drop params)) v) := by
  simp [atChild, spine_apply, spine]

variable (mode : Mode)

def bundle : Shape → {n : Nat} → Tm H n → Tm H n → Tm H n → Option (Tm H n)
  | .data,_,_,_,_ => none
  | .child,_,t,v,f => atChild name params f t v
  | .each q,_,.pi a b,v,f =>
    (bundle q b (.app (rename wk v) (.var 0)) (rename wk f)).map (mode.abstract a)
  | .split q r,_,.sigma a b,v,f =>
    mode.collect (bundle q a (.fst v) f) (bundle r (inst0 (.fst v) b) (.snd v) f)
  | _,_,_,_,_ => none

def Shape.needed : Shape → Bool
  | .data => false
  | .child => true
  | .each q => q.needed
  | .split q r => q.needed || r.needed

theorem collect_some (l r : Option (Tm H n)) :
    (mode.collect l r).isSome = (l.isSome || r.isSome) := by
  cases mode <;> cases l <;> cases r <;> rfl

variable {arity : Nat} {q : Shape} {t : Tm H n}

theorem bundle_some (h : Fits name arity q t) (v f : Tm H n) :
    (bundle name params mode q t v f).isSome = q.needed := by
  induction q generalizing n with
  | data => rfl
  | child =>
    cases h
    rw [bundle,atChild_apply]
    rfl
  | each q ih =>
    cases h
    rw [bundle,Option.isSome_map,ih (by assumption)]
    rfl
  | split q r ih ik =>
    cases h
    rename_i a b l k
    have right : Fits name arity r (inst0 (.fst v) b) :=
      Fits.substitute name arity k (subst0 (.fst v))
    rw [bundle,collect_some,ih l,ik right]
    rfl

theorem collect_subst (l r : Option (Tm H n)) (θ : Sub H n m) :
    mode.collect (l.map (subst θ)) (r.map (subst θ)) =
      (mode.collect l r).map (subst θ) := by
  cases mode <;> cases l <;> cases r <;> simp [Mode.collect,subst]

theorem bundle_subst (h : Fits name arity q t) (v f : Tm H n) (θ : Sub H n m) :
    bundle name params mode q (subst θ t) (subst θ v) (subst θ f) =
      (bundle name params mode q t v f).map (subst θ) := by
  induction q generalizing n m with
  | data => rfl
  | child =>
    cases h
    simp [bundle,atChild_apply,subst,List.map_drop]
  | each q ih =>
    cases h
    have e := ih (by assumption) (.app (rename wk v) (.var 0)) (rename wk f) (liftSub θ)
    simp only [subst,subst_liftSub_wk,liftSub_zero] at e
    simp only [subst,bundle,e,Option.map_map]
    cases mode <;> rfl
  | split q r ih ik =>
    cases h
    rename_i a b l k
    have right : Fits name arity r (inst0 (.fst v) b) :=
      Fits.substitute name arity k (subst0 (.fst v))
    have second := ik right (.snd v) f θ
    have first := ih l (.fst v) f θ
    simp only [subst,subst_inst0] at first second
    simp only [subst,bundle,first,second,collect_subst]

/-- A position has the same address in the typing rule and in a
recursive call. Reading the call performs only the local beta and
projection contractions introduced by packaging it. -/
def Mode.enter (v : Tm H n) : Mode → Tm H n → Option (Tm H n)
  | .hypothesis, .pi _ b | .call, .lam b => some (inst0 v b)
  | _, _ => none

/-- The second type in a collected pair was weakened from the same
context as the first. Opening cancels that weakening; its dummy slot
is unused. This is not a projection rule for arbitrary sums. -/
def Mode.pieces : Mode → Tm H n → Option (Tm H n × Tm H n)
  | .hypothesis, .sigma x y => some (x,inst0 x y)
  | .call, .pair x y => some (x,y)
  | _,_ => none

def takeLeft (l r : Bool) (a : Option (Tm H n)) : Option (Tm H n) :=
  if l then if r then (a.bind mode.pieces).map Prod.fst else a else none

def takeRight (l r : Bool) (a : Option (Tm H n)) : Option (Tm H n) :=
  if r then if l then (a.bind mode.pieces).map Prod.snd else a else none

theorem recover (l r : Option (Tm H n)) :
    takeLeft mode l.isSome r.isSome (mode.collect l r) = l ∧
    takeRight mode l.isSome r.isSome (mode.collect l r) = r := by
  cases mode <;> cases l <;> cases r <;>
    simp [takeLeft,takeRight,Mode.collect,Mode.pieces]

def extract : Shape → Option (Tm H n) → Route H n → Option (Tm H n)
  | .child,x,.here => x
  | .each p,x,.atInput a r => extract p (x.bind (Mode.enter a mode)) r
  | .split p q,x,.first r => extract p (takeLeft mode p.needed q.needed x) r
  | .split p q,x,.second r => extract q (takeRight mode p.needed q.needed x) r
  | _,_,_ => none

theorem extract_bundle (h : Fits name arity q t) (v f : Tm H n) (r : Route H n) :
    extract mode q (bundle name params mode q t v f) r =
      (follow q t v r).bind (fun z => atChild name params f z.1 z.2) := by
  induction r generalizing q t v with
  | here => cases h <;> simp [extract,follow,bundle]
  | first path ih =>
    cases h <;> simp only [extract,follow,Option.bind_none]
    rename_i a b l j left right
    have second : Fits name arity b (inst0 (.fst v) j) :=
      Fits.substitute name arity right (subst0 (.fst v))
    rw [bundle,← bundle_some name params mode left (.fst v) f,
        ← bundle_some name params mode second (.snd v) f,(recover ..).1]
    exact ih left _
  | second path ih =>
    cases h <;> simp only [extract,follow,Option.bind_none]
    rename_i a b l j left right
    have second : Fits name arity b (inst0 (.fst v) j) :=
      Fits.substitute name arity right (subst0 (.fst v))
    rw [bundle,← bundle_some name params mode left (.fst v) f,
        ← bundle_some name params mode second (.snd v) f,(recover ..).2]
    exact ih second _
  | atInput a path ih =>
    cases h <;> simp only [extract,follow,Option.bind_none]
    rename_i p x y inner
    have slot : Fits name arity p (inst0 a y) :=
      Fits.substitute name arity inner (subst0 a)
    rw [← ih slot (.app v a),bundle]
    have opened := bundle_subst name params mode inner
      (.app (rename wk v) (.var 0)) (rename wk f) (subst0 a)
    change bundle _ _ _ p (inst0 a y) (inst0 a _) (inst0 a _) = _ at opened
    rw [inst0_rename_wk] at opened
    have beta : inst0 a (.app (rename wk v) (.var 0)) = .app v a := by
      change Tm.app (inst0 a (rename wk v)) a = _
      rw [inst0_rename_wk]
    rw [beta] at opened
    rw [opened]
    cases mode <;> cases bundle name params _ p y (.app (rename wk v) (.var 0))
      (rename wk f) <;> rfl

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths
