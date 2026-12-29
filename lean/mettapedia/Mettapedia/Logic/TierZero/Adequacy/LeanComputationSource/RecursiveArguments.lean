module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursiveOccurrences
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EveryProduct
public import Mettapedia.Languages.Lean.Spec.RecursiveApplication
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AtMotive
import all Init.Data.Repr
import all Lean.Level

/-!
# The indices and internal arguments of a recursive field

The type of the field controls how far to go under fresh binders.
At the innermost application both outputs must use the indices of
that same family.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace RecursiveArguments

open Elimination (under)
open AppliedFamily (appAt field)
open UnseenValues (head const)
open ContainerInstance (applyArgs shift underHead)
open RecursiveOccurrences (ask use lamAt recovers_iff product_injective unchanged)
open RecursorFacts (motive)
open AtMotive (along)
open FieldIndices (Scope)
open FieldIndices.Scope (lam)
open ParametricSource (ParameterTerms)
open Mettapedia.Languages.Lean
open Spec.RecursiveApplication

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {env : Scope B Γ}

noncomputable section

/-- After its common parameters a family is constant-headed or
applied. The shape distinguishes looking up the motive from crossing
a binder of the recursive field. -/
inductive Headed : T B Γ expr → Prop
  | root (h : T B Γ head) : Headed (const h)
  | application (f x : T B Γ expr) : Headed (appAt noSorts f x)

theorem Headed.reopen {g : T B (head :: Γ) expr} (known : Headed g) :
    Headed (reopenUnder expr g) := by
  cases known with
  | root h => exact .root (reopenUnder expr h)
  | application f x => exact .application (reopenUnder expr f) (reopenUnder expr x)

theorem Headed.args {s : Ty H V} {g : T B (s :: Γ) expr}
    (known : Headed g) (xs : List (T B Γ expr)) : Headed (along g xs) := by
  cases xs using List.reverseRecOn with
  | nil => exact known
  | append_singleton ys a => rw [AtMotive.last]; exact .application _ _

theorem Headed.parameters (xs : List (T B Γ expr)) : Headed (underHead xs) :=
  Headed.args (.root (.var .zero)) xs

theorem Headed.distinct {g : T B Γ expr} (known : Headed g)
    {w : T B Γ expr} {xs : T B (expr :: Γ) expr} : g ≠ field w xs := by
  cases known <;> nofun

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
  {d : T B Γ head} {p : T B Γ expr} {g : T B (head :: Γ) expr}

/-- Only the motive is read from the local assumptions. No assumptions
can answer the queries about the indices or the recursive field. -/
structure Context (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ)
    (d : T B Γ head) (p : T B Γ expr) (g : T B (head :: Γ) expr) : Prop where
  clean : ∀ a, A a → RecursiveOccurrences.Clear a ∧ AtMotive.Clear a ∧
    Introductions.Clear (judgment% "motive") a
  quiet : ∀ a ∈ hs, RecursiveOccurrences.Clear a ∧ AtMotive.Clear a
  roles : RecursorFacts.Scoped hs
  entry : ∃ t s, motive d t g s p ∈ hs
  headed : Headed g

theorem Context.weaken (ctx : Context A hs d p g) :
    Context A (FamilyFormation.below expr hs) (under d) (under p) (reopenUnder expr g) := by
  refine ⟨ctx.clean,?_,ctx.roles.weaken,?_,ctx.headed.reopen⟩
  · intro j mem
    obtain ⟨k,old,rfl⟩ := List.mem_map.mp mem
    exact ⟨(ctx.quiet k old).1,(ctx.quiet k old).2⟩
  · obtain ⟨t,s,known⟩ := ctx.entry
    exact ⟨under t,under s,List.mem_map.mpr ⟨_,known,rfl⟩⟩

/-- A fresh slot occupied by the declared family, with its parameters,
satisfies the context conditions. Older hypotheses retain their order. -/
theorem introduce (clean : ∀ a, A a → RecursiveOccurrences.Clear a ∧ AtMotive.Clear a ∧
    Introductions.Clear (judgment% "motive") a)
    (quiet : ∀ a ∈ hs, RecursiveOccurrences.Clear a ∧ AtMotive.Clear a)
    (roles : RecursorFacts.Scoped hs) (params : List (T B Γ expr)) (t s : T B Γ expr) :
    let f := reopenUnder expr (underHead params)
    Context A (motive (under d) (under t) f (under s) (.var .zero) ::
        FamilyFormation.below expr hs) (under d) (.var .zero) f := by
  refine ⟨clean,?_,roles.bind_motive _ _ _ _,⟨_,_,List.mem_cons_self⟩,
    (Headed.parameters params).reopen⟩
  intro j mem
  rcases List.mem_cons.mp mem with rfl | earlier
  · exact ⟨by nofun,by nofun⟩
  obtain ⟨k,old,rfl⟩ := List.mem_map.mp earlier
  exact ⟨(quiet k old).1,(quiet k old).2⟩

variable [DecidableEq V]

theorem Context.has_indices (ctx : Context A hs d p g) {f i}
    (step : From A ⟨Γ,hs,AtMotive.ask f d p i⟩) :
    ∃ xs, f = along g xs ∧ i = along (.var .zero) xs := by
  obtain ⟨_,_,_,xs,known,l,r⟩ := (AtMotive.iff_spine
    (fun a h => (ctx.clean a h).2.1) (fun a h => (ctx.quiet a h).2)
    (fun a h => (ctx.clean a h).2.2) _ _ _ _).mp step
  obtain ⟨_,_,entry⟩ := ctx.entry
  obtain ⟨_,_,rfl,_⟩ := ctx.roles.unique_motive entry known
  exact ⟨xs,l,r⟩

/-- The order and multiplicity of the argument occurrences in an
index list are determined by the input. -/
theorem terminal (ctx : Context A hs d p g) (xs : List (T B Γ expr)) (a : T B Γ expr)
    (e v : T B (expr :: Γ) expr) :
    From A ⟨Γ,hs,ask (along g xs) a d p e v⟩ ↔
      e = use (along (.var .zero) xs) a ∧ v = e := by
  rw [recovers_iff (fun a h => (ctx.clean a h).1) (fun a h => (ctx.quiet a h).1)]
  constructor
  · intro step
    generalize inp : along g xs = f at step
    cases step with
    | first _ atIndex =>
      obtain ⟨ys,same,rfl⟩ := ctx.has_indices atIndex
      cases AtMotive.indices_unique (inp.trans same)
      exact ⟨rfl,rfl⟩
    | more => exact ((ctx.headed.args xs).distinct inp).elim
  · rintro ⟨rfl,rfl⟩
    obtain ⟨_,_,entry⟩ := ctx.entry
    exact .first _ (AtMotive.use_motive entry xs)

/-- Omitting an index, inserting one, exchanging unequal arguments
or changing the recursive field cannot be repaired by the other
output of the judgment. -/
theorem changed (ctx : Context A hs d p g) (xs ys : List (T B Γ expr))
    (a b : T B Γ expr) (v : T B (expr :: Γ) expr)
    (different : xs ≠ ys ∨ a ≠ b) :
    ¬ From A ⟨Γ,hs,ask (along g xs) a d p (use (along (.var .zero) ys) b) v⟩ := by
  intro found
  obtain ⟨same,_⟩ := (terminal ctx xs a _ _).mp found
  obtain ⟨args,arg⟩ := AtMotive.app_injective same
  rcases different with inputs | fieldName
  · exact inputs (AtMotive.indices_unique args.symm)
  · exact fieldName (AtMotive.shift_injective arg.symm)

theorem argument (ctx : Context A hs d p g)
    (f : T B (head :: expr :: Γ) expr) (w a : T B Γ expr)
    (e v : T B (expr :: Γ) expr) :
    From A ⟨Γ,hs,ask (field (shift head w) (swapFirst f)) a d p e v⟩ ↔
      ∃ e' v', e = field (under w) (swapFirst e') ∧ v = lam (under w) (swapFirst v') ∧
        From A ⟨expr :: Γ,FamilyFormation.below expr hs,
          ask f (MotiveTelescope.applied a) (under d) (under p) e' v'⟩ := by
  rw [recovers_iff (fun a h => (ctx.clean a h).1) (fun a h => (ctx.quiet a h).1)]
  constructor
  · intro step
    generalize inp : field (shift head w) (swapFirst f) = z at step
    cases step with
    | first _ atIndex =>
      obtain ⟨xs,same,_⟩ := ctx.has_indices atIndex
      exact ((ctx.headed.args xs).distinct (inp.trans same).symm).elim
    | more _ _ _ _ h =>
      have domain := AtMotive.shift_injective (product_injective inp).1
      have rest := unchanged (product_injective inp).2
      cases domain
      cases rest
      exact ⟨_,_,rfl,rfl,h⟩
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact .more _ _ _ _ h


open Determined (Telescope)
open ScopedConstructors (product aligned Width)
open Spec.Expr (appN)
open Mettapedia.OSLF.Binding (inst inst_weaken)

omit [DecidableEq V] in
/-- The field's family head stays abstract even under dependent
products. A new term binder is inserted after this head. -/
def family : {Ω : List (Ty H V)} → Telescope B Ω → T B (head :: Ω) expr → T B (head :: Ω) expr
  | _,.result args,f => along f args
  | _,.add w rest,f => field (shift head w) (swapFirst (family rest (reopenUnder expr f)))

abbrev Pair (B : Frame (Constructor.signature Terms V)) (Γ : List (Ty H V)) :=
  T B (expr :: Γ) expr × T B (expr :: Γ) expr

def plug (side : Form) (w : Pair B Γ) (u : T B Γ expr) : T B Γ expr :=
  inst (S := ParameterTerms Terms B) (match side with
    | .hypothesis => w.1
    | .call => w.2) u

def both (w : T B Γ expr) (pair : Pair B (expr :: Γ)) : Pair B Γ :=
  (field (under w) (swapFirst pair.1),lam (under w) (swapFirst pair.2))

abbrev Replies (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ)
    (g : T B (head :: Γ) expr) (d : T B Γ head) (p a : T B Γ expr)
    (ts : Telescope B Γ) (outputs : Pair B Γ) :=
  From A ⟨Γ,hs,ask (family ts g) a d p outputs.1 outputs.2⟩

theorem determined (ctx : Context A hs d p g) (ts : Telescope B Γ) (a : T B Γ expr) :
    ∃! outputs, Replies A hs g d p a ts outputs := by
  induction ts with
  | result args =>
    let e := use (along (.var .zero) args) a
    refine ⟨(e,e),(terminal ctx args a _ _).mpr ⟨rfl,rfl⟩,?_⟩
    rintro ⟨x,y⟩ found
    obtain ⟨rfl,rfl⟩ := (terminal ctx args a x y).mp found
    rfl
  | add w rest ih =>
    obtain ⟨pair,correct,unique⟩ := ih ctx.weaken (MotiveTelescope.applied a)
    have step := argument ctx (family rest (reopenUnder expr g)) w a
    refine ⟨both w pair,(step _ _).mpr ⟨_,_,rfl,rfl,correct⟩,?_⟩
    rintro ⟨x,y⟩ found
    obtain ⟨x',y',rfl,rfl,inside⟩ := (step x y).mp found
    exact congrArg (both w) (unique (x',y') inside)

section
omit [DecidableEq V]

theorem applies {is : List Spec.Expr} {args : List (T B Γ expr)}
    (rendering : ScopedConstructors.arguments env is = some args)
    {q : Spec.Expr} {u : T B Γ expr} (written : env.write q = some u) :
    env.write (appN q is) = some (applyArgs u args) := by
  have values := aligned rendering
  clear rendering
  induction values generalizing q u with
  | nil => exact written
  | @cons i t is args left _ ih =>
    rw [appN]
    have at_i : env.write (.app q i) = some (appAt noSorts u t) := by
      rw [Scope.write,written,left]
      rfl
    exact ih at_i

theorem supply_args (args : List (T B Γ expr)) (u : T B Γ expr) :
    inst (S := ParameterTerms Terms B) (along (.var .zero) args) u = applyArgs u args := by
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys a ih =>
    rw [AtMotive.last]
    change appAt noSorts (inst (S := ParameterTerms Terms B) (along (.var .zero) ys) u)
      (inst (S := ParameterTerms Terms B) (weaken a) u) = _
    rw [ih,inst_weaken]
    simp [applyArgs]

theorem end_at (args : List (T B Γ expr)) (a u : T B Γ expr) (side : Form) :
    let e := use (along (.var .zero) args) a
    plug side (e,e) u = appAt noSorts (applyArgs u args) a := by
  have same : plug side (use (along (.var .zero) args) a,use (along (.var .zero) args) a) u =
      inst (S := ParameterTerms Terms B) (use (along (.var .zero) args) a) u := by cases side <;> rfl
  dsimp only
  rw [same]
  change appAt noSorts (inst (S := ParameterTerms Terms B) (along (.var .zero) args) u)
    (inst (S := ParameterTerms Terms B) (weaken a) u) = _
  rw [supply_args,inst_weaken]

theorem under_product (pair : Pair B (expr :: Γ)) (w u : T B Γ expr) :
    plug .hypothesis (both w pair) u = field w (plug .hypothesis pair (under u)) := by
  change field (inst (S := ParameterTerms Terms B) (weaken w) u)
    (Mettapedia.OSLF.Binding.bind (liftSub (extend u) [expr]) (swapFirst pair.1)) = _
  rw [inst_weaken,fill_exchanged]
  rfl

theorem under_lambda (pair : Pair B (expr :: Γ)) (w u : T B Γ expr) :
    plug .call (both w pair) u = lam w (plug .call pair (under u)) := by
  change lam (inst (S := ParameterTerms Terms B) (weaken w) u)
    (Mettapedia.OSLF.Binding.bind (liftSub (extend u) [expr]) (swapFirst pair.2)) = _
  rw [inst_weaken,fill_exchanged]
  rfl

end

/-- The two results have different uses for the same recursive
field. Supplying any well-scoped operator to either result computes
the rendering of the corresponding operation on de Bruijn terms. -/
theorem agrees (ctx : Context A hs d p g) (side : Form)
    {ws is : List Spec.Expr} {ts : Telescope B Γ}
    (rendering : product is env ws = some ts)
    {x q : Spec.Expr} {a u : T B Γ expr}
    (subject : env.write x = some a) (operator : env.write q = some u)
    {pair : Pair B Γ} (found : Replies A hs g d p a ts pair) :
    env.write (build side ws is x q) = some (plug side pair u) := by
  induction ws generalizing Γ x q with
  | nil =>
    rw [product,Option.map_eq_some_iff] at rendering
    obtain ⟨args,indices,rfl⟩ := rendering
    obtain ⟨e,v⟩ := pair
    obtain ⟨rfl,rfl⟩ := (terminal ctx args a e v).mp found
    rw [build,Scope.write,applies indices operator,subject]
    exact congrArg some (end_at args a u side).symm
  | cons w ws ih =>
    rw [product] at rendering
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at rendering
    obtain ⟨y,domain,rest,suffix,eq⟩ := rendering
    cases eq
    obtain ⟨e,v⟩ := pair
    obtain ⟨l,r,rfl,rfl,answer⟩ :=
      (argument ctx (family rest (reopenUnder expr g)) y a e v).mp found
    have lifted : env.push.write (q.liftN 1) = some (under u) := by
      rw [ScopeShift.push_write,operator]
      rfl
    have inner := ih ctx.weaken suffix (ScopeShift.apply_fresh subject) lifted
      (pair := (l,r)) answer
    change env.write (build side _ _ _ _) = some (plug side (both y (l,r)) u)
    cases side with
    | hypothesis =>
      rw [build,Form.bind,Scope.write,under_product,domain,RecursorProducts.fresh,inner]
      rfl
    | call =>
      rw [build,Form.bind,Scope.write,under_lambda,domain,RecursorProducts.fresh,inner]
      rfl

/-- Characterize a closed question, including existence and
uniqueness. Both the field and the supplied operator are checked in
the original scope. -/
def Gives (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ)
    (env : Scope B Γ) (g : T B (head :: Γ) expr) (d : T B Γ head) (p : T B Γ expr)
    (side : Form) (ws is : List Spec.Expr) (x q : Spec.Expr) (y : T B Γ expr) : Prop :=
  ∃ ts a u pair, product is env ws = some ts ∧ env.write x = some a ∧ env.write q = some u ∧
    Replies A hs g d p a ts pair ∧ plug side pair u = y

theorem exact_result (ctx : Context A hs d p g) (side : Form)
    {n : Nat} {ws is : List Spec.Expr} {x q : Spec.Expr}
    (width : Width env n) (domains : TelClosed n ws)
    (indices : ∀ i ∈ is, i.ClosedN (n + ws.length))
    (subject : x.ClosedN n) (operator : q.ClosedN n) :
    let query := Gives A hs env g d p side ws is x q
    (∃! y, query y) ∧ ∀ y, query y ↔ env.write (build side ws is x q) = some y := by
  obtain ⟨ts,rendering⟩ := Option.isSome_iff_exists.mp
    ((ScopedConstructors.product_iff width ws is).mpr ⟨domains,indices⟩)
  obtain ⟨a,arg⟩ := Option.isSome_iff_exists.mp ((ScopedConstructors.write_iff width x).mpr subject)
  obtain ⟨u,op⟩ := Option.isSome_iff_exists.mp ((ScopedConstructors.write_iff width q).mpr operator)
  obtain ⟨pair,found,_⟩ := determined ctx ts a
  have written := agrees ctx side rendering arg op found
  have value : Gives A hs env g d p side ws is x q (plug side pair u) :=
    ⟨ts,a,u,pair,rendering,arg,op,found,rfl⟩
  have forward : ∀ y, Gives A hs env g d p side ws is x q y →
      env.write (build side ws is x q) = some y := by
    rintro _ ⟨_,_,_,_,shown,f,k,answer,rfl⟩
    exact agrees ctx side shown f k answer
  refine ⟨⟨_,value,fun y h => Option.some.inj ((forward y h).symm.trans written)⟩,
    fun y => ⟨forward y,fun h => ?_⟩⟩
  exact Option.some.inj (written.symm.trans h) ▸ value


variable {decl : InductDecl} {fs : List Spec.Field} {pos j : Nat} {ws is : List Spec.Expr}

omit [DecidableEq V] in
theorem placed (block : Nat) (fields : InductDecl.FieldsScoped decl decl.nparams fs)
    (recursive : (pos,ws,j,is) ∈ InductDecl.recFields fs) :
    let n := decl.nparams + block + fs.length
    let inputs := domains decl block fs.length pos ws
    TelClosed n inputs ∧ ∀ x ∈ arguments decl block fs.length pos ws.length is,
        x.ClosedN (n + inputs.length) := by
  obtain ⟨hp,_,hxs,his⟩ := InductDecl.Scoped.recField fields recursive
  dsimp only at hp hxs his ⊢
  constructor
  · exact ((hxs.map InductDecl.closedN_toRec).liftTel.liftTel).mono (by omega)
  · intro x mem
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp mem
    apply (((InductDecl.closedN_toRec (his i inside)).liftN _ _).liftN _ _).mono
    rw [arity]
    omega

/-- Supply a particular function to the family, as happens at a
minor premise or the right side of a computation equation. -/
def Supplied (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ)
    (env : Scope B Γ) (g : T B (head :: Γ) expr) (d : T B Γ head) (p : T B Γ expr)
    (side : Form) (ws is : List Spec.Expr) (x : Spec.Expr) (op y : T B Γ expr) : Prop :=
  ∃ ts a pair, product is env ws = some ts ∧ env.write x = some a ∧
    Replies A hs g d p a ts pair ∧ plug side pair op = y

omit [DecidableEq V] in
theorem at_operator {side : Form} {q : Spec.Expr} {op : T B Γ expr}
    (given : env.write q = some op) (x : Spec.Expr) :
    Gives A hs env g d p side ws is x q = Supplied A hs env g d p side ws is x op := by
  funext y
  apply propext
  constructor
  · rintro ⟨ts,a,u,pair,tel,arg,body,found,out⟩
    cases Option.some.inj (body.symm.trans given)
    exact ⟨ts,a,pair,tel,arg,found,out⟩
  · rintro ⟨ts,a,pair,tel,arg,found,out⟩
    exact ⟨ts,a,op,pair,tel,arg,given,found,out⟩

/-- Under motives and fields, the unique type obtained by filling the
first answer with the recorded motive is the specification's
inductive hypothesis for precisely this occurrence. -/
theorem ih_type (ctx : Context A hs d p g)
    (fields : InductDecl.FieldsScoped decl decl.nparams fs)
    (recursive : (pos,ws,j,is) ∈ InductDecl.recFields fs)
    (width : Width env (decl.nparams + decl.ntypes + fs.length))
    (position : env.write (.bvar (fs.length + (decl.ntypes - 1 - j))) = some p) :
    let query := Supplied A hs env g d p .hypothesis (domains decl decl.ntypes fs.length pos ws)
      (arguments decl decl.ntypes fs.length pos ws.length is) (.bvar (fs.length - 1 - pos)) p
    (∃! y, query y) ∧ ∀ y, query y ↔ env.write (decl.ihType fs.length (pos,ws,j,is)) = some y := by
  obtain ⟨hp,hj,_⟩ := InductDecl.Scoped.recField fields recursive
  dsimp only at hp hj
  obtain ⟨ready,indices⟩ := placed decl.ntypes fields recursive
  have eq := exact_result ctx .hypothesis width ready indices
    (Spec.closedN_bvar (i := fs.length - 1 - pos) (by omega))
    (Spec.closedN_bvar (i := fs.length + (decl.ntypes - 1 - j)) (by omega))
  rw [RecursiveApplication.hypothesis,at_operator position] at eq
  exact eq

/-- The extra method binders move the free indices and the telescopes
together. The field receives every internal argument. The recursor
receives its parameters, motives and methods before the indices. -/
theorem ih_value (ctx : Context A hs d p g)
    (fields : InductDecl.FieldsScoped decl decl.nparams fs)
    (recursive : (pos,ws,j,is) ∈ InductDecl.recFields fs)
    (width : Width env (decl.nparams + decl.ntypes + decl.nminors + fs.length))
    {op : T B Γ expr} (operator : env.write (decl.recHead fs.length 0 j) = some op) :
    let block := decl.ntypes + decl.nminors
    let query := Supplied A hs env g d p .call (domains decl block fs.length pos ws)
      (arguments decl block fs.length pos ws.length is) (.bvar (fs.length - 1 - pos)) op
    (∃! y, query y) ∧ ∀ y, query y ↔ env.write (decl.ihValue fs.length (pos,ws,j,is)) = some y := by
  have hp := (InductDecl.Scoped.recField fields recursive).1
  dsimp only at hp
  obtain ⟨ready,indices⟩ := placed (decl.ntypes + decl.nminors) fields recursive
  rw [Nat.add_assoc decl.nparams decl.ntypes decl.nminors] at width
  have eq := exact_result ctx .call width ready indices
    (Spec.closedN_bvar (i := fs.length - 1 - pos) (by omega))
    (InductDecl.closedN_recHead (decl := decl) (nf := fs.length) (n := 0) (j := j) (by omega))
  rw [RecursiveApplication.call,at_operator operator] at eq
  exact eq

end

end RecursiveArguments
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
