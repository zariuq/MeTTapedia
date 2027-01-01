module

public import Mettapedia.GSLT.Compilation.Correctness.DefinitionSubstitution

/-!
# Naturality of expansion under open substitution

A finite family of operation definitions acts on arbitrary open terms.
The expansion of a substituted term agrees literally with first
expanding the assignment and the term, then applying that assignment.
An argument can itself contain an operation being expanded, even under
an enclosing binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Expansion

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (Assignment lift substitute substituteList lift_lift substitute_id)
open QuoteEnvironment (insertAt lift_insertAt liftBVars_eq_substitute)

/-- A family with the syntactic hypotheses of the substitution law.
A spread is checked separately because it inspects an operand's shape. -/
structure Family (l : LanguageDef.Source) where
  entries : List Definition
  checked : entries.all (Definition.verify l)
  tails : ∀ u ∈ entries, ∀ e, l.equations[u.position]? = some e → e.right.restFree

namespace Family

variable {l : LanguageDef.Source} (F : Family l) (env : Engine.RelationEnv)

def inspect (l : LanguageDef.Source) (entries : List Definition) : Option (Family l) :=
  if verified : entries.all (Definition.verify l) then
    if ok : entries.all (fun u => (l.equations[u.position]?).all (fun e => e.right.restFree)) then
      some ⟨entries,verified,by
        intro u mem e read
        have h := List.all_eq_true.mp ok u mem
        rw [read] at h
        exact h⟩
    else none
  else none



theorem ready : Available env l (Definition.choose F.entries) :=
  Definition.available env l F.entries F.checked

def render (x : Pattern) := (expand env l (Definition.choose F.entries) [] 0 x).get (total env l _ (F.ready env) [] 0 x)

def head (d : Nat) (op : String) (args : List Pattern) : Option Pattern :=
  match Definition.choose F.entries [] d op args with
  | none => some (.apply op args)
  | some u => read env l u d (.apply op args)

theorem head_natural (op : String) (xs : List Pattern) (σ : Assignment) (d d' : Nat) :
    F.head env d' op (xs.map (substitute σ)) =
      (F.head env d op xs).map (substitute σ) := by
  simp only [head,Definition.choose,List.length_map]
  cases chosen : F.entries.find? (fun u => u.operator == op && u.parameters.length == xs.length) with
  | none => simp [substitute]
  | some u =>
    have inside := List.mem_of_find?_eq_some chosen
    have accepted := List.all_eq_true.mp F.checked _ inside
    obtain ⟨e,decl,distinct,left,unset,plain,scope,_⟩ := (Definition.verify_iff l u).mp accepted
    have requested := List.find?_some chosen
    simp only [Bool.and_eq_true,beq_iff_eq] at requested
    exact application_substitutes env l decl (by rw [left,requested.1]) distinct unset plain
      scope (F.tails u inside e decl) xs requested.2.symm σ d d'

/-- The assignments agree after extending the scope by any number of
local variables. This one hypothesis handles lambda, simultaneous
binding and explicit substitution. -/
def Related (σ τ : Assignment) : Prop :=
  ∀ n i p d, expand env l (Definition.choose F.entries) p d (lift n σ i) = some (lift n τ i)

variable {F env} {σ τ : Assignment}

theorem Related.under (h : F.Related env σ τ) (k : Nat) :
    F.Related env (lift k σ) (lift k τ) := by
  intro n i p d
  rw [lift_lift,lift_lift]
  exact h _ _ _ _

mutual

theorem natural {σ τ : Assignment} (h : F.Related env σ τ) (p q : List Nat) (d e : Nat) : ∀ x,
    expand env l (Definition.choose F.entries) q e (substitute σ x) = (expand env l (Definition.choose F.entries) p d x).map (substitute τ)
  | .bvar i => by simpa only [ContextSubstitution.lift_zero] using! h 0 i q e
  | .fvar _ => rfl
  | .lambda name t => by
    simp only [substitute,expand]
    rw [natural (h.under 1) (p ++ [0]) (q ++ [0]) (d+1) (e+1) t]
    cases expand env l (Definition.choose F.entries) (p ++ [0]) (d+1) t <;> rfl
  | .multiLambda n nms t => by
    simp only [substitute,expand]
    rw [natural (h.under n) (p ++ [0]) (q ++ [0]) (d+n) (e+n) t]
    cases expand env l (Definition.choose F.entries) (p ++ [0]) (d+n) t <;> rfl
  | .subst t u => by
    simp only [substitute,expand]
    rw [natural (h.under 1) (p ++ [0]) (q ++ [0]) (d+1) (e+1) t,
      natural h (p ++ [1]) (q ++ [1]) d e u]
    cases expand env l (Definition.choose F.entries) (p ++ [0]) (d+1) t <;> cases expand env l (Definition.choose F.entries) (p ++ [1]) d u <;> rfl
  | .collection k xs rest => by
    simp only [substitute,expand]
    rw [naturalFields h p q d e 0 xs]
    cases children env l (Definition.choose F.entries) p d 0 xs <;> rfl
  | .apply op xs => by
    change (children env l (Definition.choose F.entries) q e 0 (substituteList σ xs)).bind (F.head env e op) =
      ((children env l (Definition.choose F.entries) p d 0 xs).bind (F.head env d op)).map (substitute τ)
    rw [naturalFields h p q d e 0 xs]
    cases children env l (Definition.choose F.entries) p d 0 xs with
    | none => rfl
    | some ys =>
      simp only [Option.map_some,Option.bind_some,ContextSubstitution.substituteList_eq_map]
      exact F.head_natural env op ys τ d e
termination_by structural x => x

theorem naturalFields {σ τ : Assignment} (h : F.Related env σ τ) (p q : List Nat) (d e i : Nat) : ∀ xs,
    children env l (Definition.choose F.entries) q e i (substituteList σ xs) =
      (children env l (Definition.choose F.entries) p d i xs).map (substituteList τ)
  | [] => rfl
  | x :: xs => by
    simp only [substituteList,children]
    rw [natural h (p ++ [i]) (q ++ [i]) d e x,naturalFields h p q d e (i+1) xs]
    cases expand env l (Definition.choose F.entries) (p ++ [i]) d x <;> cases children env l (Definition.choose F.entries) p d (i+1) xs <;> rfl
termination_by structural xs => xs

end

variable (F env)

theorem insertion (i n : Nat) : F.Related env (insertAt i n) (insertAt i n) := by
  intro k j p d
  rw [lift_insertAt]
  unfold insertAt
  split <;> rfl

theorem anywhere (p d x) : expand env l (Definition.choose F.entries) p d x = some (F.render env x) := by
  have same := natural (F := F) (env := env) (σ := Pattern.bvar) (τ := Pattern.bvar)
    (fun n i _ _ => by rw [ContextSubstitution.lift_identity]; rfl) [] p 0 d x
  have seen : expand env l (Definition.choose F.entries) [] 0 x = some (F.render env x) := (Option.some_get _).symm
  simpa only [substitute_id,seen,Option.map_some] using same

theorem lift_render (x : Pattern) (p d n) :
    expand env l (Definition.choose F.entries) p d (Substitution.liftBVars 0 n x) =
      some (Substitution.liftBVars 0 n (F.render env x)) := by
  rw [liftBVars_eq_substitute,liftBVars_eq_substitute,
    natural (F.insertion env 0 n) [] p 0 d x,F.anywhere]
  rfl

theorem substitute_render (σ : Assignment) (x : Pattern) :
    F.render env (substitute σ x) = substitute (F.render env ∘ σ) (F.render env x) := by
  have h : F.Related env σ (F.render env ∘ σ) := by
    intro n i p d
    unfold lift
    split
    · rfl
    · exact F.lift_render env _ _ _ _
  have commute := natural h [] [] 0 0 x
  rw [F.anywhere,F.anywhere,Option.map_some] at commute
  exact Option.some.inj commute

theorem bind (body value : Pattern) :
    F.render env (Substitution.instantiateBVar value body) =
      Substitution.instantiateBVar (F.render env value) (F.render env body) := by
  rw [← ContextSubstitution.substitute_single_eq_instantiateBVar, ← ContextSubstitution.substitute_single_eq_instantiateBVar,
    F.substitute_render]
  have same : F.render env ∘ ContextSubstitution.single value =
      ContextSubstitution.single (F.render env value) := by
    funext i
    cases i <;> rfl
  rw [same]

section Map

variable {A B : Stage} (f : A ⟶ B) (family : Family B.definition)

def interpret : DefinedMap A B :=
  ⟨f,Definition.choose family.entries,family.ready B.provider⟩

theorem image (x : Pattern) :
    (family.interpret f).render x = family.render B.provider (f.term x) := by
  have yes := family.anywhere B.provider [] x.looseBVarRange (f.term x)
  exact Option.some.inj ((Option.some_get _).trans yes)

theorem application (x : Pattern) (σ : Assignment) :
    (family.interpret f).render (substitute σ x) =
      substitute ((family.interpret f).render ∘ σ) ((family.interpret f).render x) := by
  rw [family.image,family.image]
  have spell : (family.interpret f).render =
      family.render B.provider ∘ f.term := funext (family.image f)
  rw [spell,show f.term (substitute σ x) = substitute (f.term ∘ σ) (f.term x) from
    LanguageDef.ScopedMatchingMaps.mapPattern_substitute _ x σ,family.substitute_render]
  rfl

theorem eliminate (body value : Pattern) :
    (family.interpret f).render (Substitution.instantiateBVar value body) =
      Substitution.instantiateBVar ((family.interpret f).render value)
        ((family.interpret f).render body) := by
  rw [family.image,family.image,family.image,
    show f.term (Substitution.instantiateBVar value body) =
      Substitution.instantiateBVar (f.term value) (f.term body) from
        LanguageDef.mapPattern_instantiateBVar _ _ _,family.bind]

end Map

#print axioms application
#print axioms eliminate

#print axioms natural
#print axioms substitute_render

end Family
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Expansion
