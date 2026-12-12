module

public import Mettapedia.GSLT.Dedukti.TypePreservation
public import Mettapedia.GSLT.Dedukti.OrthogonalCheck

/-! Scoped equations for admissibility of a Dedukti rewrite. A hypothesis
extracted from a pattern holds at each typable instance, including instances
in open contexts. It may affect the type of the RHS while checking this rule.
The results concern the independent λΠ-modulo judgment. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiScopedObligations

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef LF
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx subst0 subst lift sigT lookupBody lookupType)
open Mettapedia.GSLT.Dedukti
open Mettapedia.Logic.Relation (Confluent IsNormal)

variable {θ : Theory} {Γ : Ctx} {π : LFProfile.Profile}

/-- The domain equation and result type of a typable application, derived
from independent typings of its operands. -/
theorem application_obligation (functional : Functional π)
    (confluent : Confluent (Step θ)) (headed : θ.Headed) (closed : θ.ClosedBodies)
    {f u actualArg want cod result : Term}
    (fn : HasType π θ Γ f (.pi want cod)) (arg : HasType π θ Γ u actualArg)
    (site : HasType π θ Γ (.app f u) result) :
    Conv θ actualArg want ∧ Conv θ (subst0 u cod) result := by
  obtain ⟨dom, body, fn', arg', output⟩ := site.app_inv
  have products := HasType.unique functional confluent headed closed f fn fn'
  obtain ⟨domains, bodies⟩ := Conv.pi_injective confluent headed products
  exact ⟨.trans _ _ _ (HasType.unique functional confluent headed closed u arg arg') (.symm _ _ domains),
         .trans _ _ _ (bodies.subst closed 0 u) output⟩

/-- The subterm ports licensed for extracting a pattern obligation. Lambda
and product bodies would require a change of context. -/
inductive AppSite : Term → Term → Prop where
  | here (t : Term) : AppSite t t
  | fn {f x t : Term} : AppSite f t → AppSite (.app f x) t
  | arg {f x t : Term} : AppSite x t → AppSite (.app f x) t

theorem typed_site {lhs sub : Term} (site : AppSite lhs sub) (σ : Nat → Term) {T : Term}
    (typed : HasType π θ Γ (inst σ lhs) T) : ∃ U, HasType π θ Γ (inst σ sub) U := by
  induction site generalizing T with
  | here => exact ⟨_, typed⟩
  | fn _ ih => obtain ⟨_, _, fn, _, _⟩ := typed.app_inv; exact ih fn
  | arg _ ih => obtain ⟨_, _, _, arg, _⟩ := typed.app_inv; exact ih arg

/-- At every typable substitution of the original LHS, independent operand
typings at this concrete application site entail its domain equality. -/
theorem site_obligation (functional : Functional π)
    (confluent : Confluent (Step θ)) (headed : θ.Headed) (closed : θ.ClosedBodies)
    {lhs f u haveTy want body T : Term} (site : AppSite lhs (.app f u))
    (σ : Nat → Term) (typed : HasType π θ Γ (inst σ lhs) T)
    (fn : HasType π θ Γ (inst σ f) (.pi (inst σ want) body))
    (arg : HasType π θ Γ (inst σ u) (inst σ haveTy)) :
    Conv θ (inst σ haveTy) (inst σ want) := by
  obtain ⟨_, actual⟩ := typed_site site σ typed
  exact (application_obligation functional confluent headed closed fn arg actual).1

/-- A list of scoped equations, interpreted at the same substitution and
LHS occurrence throughout an admission. -/
def Satisfies (θ : Theory) (σ : Nat → Term) (equations : List (Term × Term)) : Prop :=
  ∀ eqn ∈ equations, Conv θ (inst σ eqn.1) (inst σ eqn.2)

def Licensed (π : LFProfile.Profile) (θ : Theory) (lhs : Term) (equations : List (Term × Term)) : Prop :=
  ∀ (σ : Nat → Term) (G : Ctx) (T : Term), HasType π θ G (inst σ lhs) T → Satisfies θ σ equations

theorem empty_scope (lhs : Term) : Licensed π θ lhs [] := by
  intro _ _ _ _ _ member
  cases member

/-- Extending the scope can use typings established under the previous
hypotheses. The new equation must be witnessed at a subterm of this LHS. -/
theorem extend_scope (functional : Functional π) (confluent : Confluent (Step θ))
    (headed : θ.Headed) (closed : θ.ClosedBodies)
    {lhs f u haveTy want : Term} {old : List (Term × Term)}
    (prior : Licensed π θ lhs old) (site : AppSite lhs (.app f u))
    (operands : ∀ (σ : Nat → Term) (G : Ctx) (T : Term), HasType π θ G (inst σ lhs) T →
      Satisfies θ σ old → ∃ cod,
        HasType π θ G (inst σ f) (.pi (inst σ want) cod) ∧ HasType π θ G (inst σ u) (inst σ haveTy)) :
    Licensed π θ lhs ((haveTy,want) :: old) := by
  intro σ G T typed eqn member
  have previous := prior σ G T typed
  rcases List.mem_cons.mp member with rfl | earlier
  · obtain ⟨_, fn, arg⟩ := operands σ G T typed previous
    exact site_obligation functional confluent headed closed site σ typed fn arg
  · exact previous eqn earlier

private theorem assignments_congr (closed : θ.ClosedBodies) {σ τ : Nat → Term}
    (agree : ∀ i, Conv θ (σ i) (τ i)) (term : Term) (depth : Nat) :
    Conv θ (instantiate σ depth term) (instantiate τ depth term) := by
  induction term generalizing depth with
  | var i =>
    by_cases localVar : i < depth
    · simp [instantiate, localVar]; exact .refl _
    · simpa [instantiate, localVar] using (agree (i-depth)).lift closed depth 0
  | srt | con => exact .refl _
  | app _ _ f x => exact Conv.app (f depth) (x depth)
  | pi _ _ dom bod => exact Conv.pi (dom depth) (bod (depth+1))
  | lam _ _ dom bod => exact Conv.lam (dom depth) (bod (depth+1))

/-- A forced index replacement justified at an instance of the LHS can
expose an ordinary reduction in *any* result expression, under binders too. -/
theorem forced_reduction (closed : θ.ClosedBodies) (σ : Nat → Term) (i : Nat)
    {replacement result reduct : Term} (forced : Conv θ (σ i) (inst σ replacement))
    (reduces : Reduces θ (inst (Function.update σ i (inst σ replacement)) result) reduct) :
    Conv θ (inst σ result) reduct := by
  apply Relation.EqvGen.trans _ _ _ _ reduces.conv
  apply assignments_congr closed _ result 0
  intro j
  by_cases same : j = i
  · simpa [same] using forced
  · simpa [Function.update_of_ne same] using (show Conv θ (σ j) (σ j) from .refl _)

abbrev family (name : String) (index : Term) : Term := .app (.con name) index

/-- The two indexed families in the signature of a binary rewrite head.
The second de Bruijn index crosses the binder of the evidence argument. -/
def headType (base source target : String) : Term :=
  .pi (.con base) (.pi (family source (.var 0)) (family target (.var 1)))

def indexedRule (head arg rhs : String) : RewriteRule :=
  ⟨.app (family head (.var 0)) (.con arg), .con rhs⟩

private theorem type_of_const {name : String} {actual declared : Term}
    (entry : θ.constType name = some declared) (typed : HasType π θ Γ (.con name) actual) :
    Conv θ declared actual := by
  obtain ⟨type, lookup, converted⟩ := typed.con_inv
  cases Option.some.inj (entry.symm.trans lookup)
  exact converted

/-- The scoped equation for `head x p`. All facts about the two
constant-headed spines follow from the receiver's signature and the LHS
typing alone, even if the source family computes. -/
theorem indexed_obligation (confluent : Confluent (Step θ)) (headed : θ.Headed)
    (closed : θ.ClosedBodies) {head base src tgt p a : String} {x result : Term}
    (headDecl : θ.constType head = some (headType base src tgt))
    (argDecl : θ.constType p = some (family src (.con a)))
    (typed : HasType π θ Γ (.app (family head x) (.con p)) result) :
    Conv θ (family src (.con a)) (family src x) ∧ Conv θ (family tgt x) result := by
  obtain ⟨dom, body, inner, arg, output⟩ := typed.app_inv
  obtain ⟨dom', body', fn, _, innerType⟩ := inner.app_inv
  have schema := type_of_const headDecl fn
  obtain ⟨_, cod⟩ := Conv.pi_injective confluent headed schema
  have prod : Conv θ (.pi (family src x) (family tgt (lift 1 0 x))) (.pi dom body) :=
    .trans _ _ _ (cod.subst closed 0 x) innerType
  obtain ⟨domain, range⟩ := Conv.pi_injective confluent headed prod
  constructor
  · exact .trans _ _ _ (type_of_const argDecl arg) (.symm _ _ domain)
  · have r := range.subst closed 0 (.con p)
    simp only [subst, subst_lift_cancel] at r
    exact .trans _ _ _ r output

/-- Every typable substitution instance of `[x] keep x p --> p` preserves
its submitted result type. The proof uses the whole family equation.
No injectivity of P is required. -/
theorem keep_preserves_instance (confluent : Confluent (Step θ)) (headed : θ.Headed)
    (closed : θ.ClosedBodies) (types : θ.ClosedTypes) (formed : θ.FormedSignature π)
    {head base P p a : String} (headDecl : θ.constType head = some (headType base P P))
    (argDecl : θ.constType p = some (family P (.con a)))
    (σ : Nat → Term) (wf : WellFormedCtx π θ Γ) {T : Term}
    (typed : HasType π θ Γ (inst σ (indexedRule head p p).lhs) T) :
    HasType π θ Γ (inst σ (indexedRule head p p).rhs) T := by
  have redex : HasType π θ Γ (.app (family head (σ 0)) (.con p)) T := by
    simpa [indexedRule, inst, instantiate, lift_zero] using typed
  obtain ⟨equation, result⟩ := indexed_obligation confluent headed closed headDecl argDecl redex
  obtain ⟨_, sort⟩ := redex.app_correct closed types formed wf
  exact .conv (.con argDecl) (.trans _ _ _ equation result) sort

private theorem reduces_rigid_app (headed : θ.Headed) {name : String} (static : ¬θ.Defines name)
    {f u result : Term} (head : headConst f = some name) (steps : Reduces θ (.app f u) result) :
    ∃ g v, result = .app g v ∧ Reduces θ f g ∧ Reduces θ u v := by
  induction steps with
  | refl => exact ⟨f, u, rfl, .refl, .refl⟩
  | tail _ step ih =>
    obtain ⟨g, v, rfl, fn, arg⟩ := ih
    rcases step.app_inv with root | ⟨g', inner, rfl⟩ | ⟨v', inner, rfl⟩
    · have current : headConst g = some name := Reduces.headConst_rigid headed static head fn
      exact (RootStep.not_of_rigid headed static (source := .app g v) current root).elim
    · exact ⟨g', v, rfl, fn.tail inner, arg⟩
    · exact ⟨g, v', rfl, fn, arg.tail inner⟩

/-- At a static head, both ports of equal applications can be projected,
including when each function already has arguments. -/
theorem static_app_ports (confluent : Confluent (Step θ)) (headed : θ.Headed) {name : String}
    (static : ¬θ.Defines name) {f g x y : Term}
    (left : headConst f = some name) (right : headConst g = some name)
    (eqn : Conv θ (.app f x) (.app g y)) : Conv θ f g ∧ Conv θ x y := by
  obtain ⟨common,l,r⟩ := (conv_iff_joinable confluent).mp eqn
  obtain ⟨f',x',rfl,lf,lx⟩ := reduces_rigid_app headed static left l
  obtain ⟨g',y',same,rg,ry⟩ := reduces_rigid_app headed static right r
  cases same
  exact ⟨.trans _ _ _ lf.conv (.symm _ _ rg.conv), .trans _ _ _ lx.conv (.symm _ _ ry.conv)⟩

/-- The semantic capability required to cancel a unary family on a scoped equation. -/
def Cancellable (θ : Theory) (f : String) : Prop :=
  ∀ x y, Conv θ (family f x) (family f y) → Conv θ x y

theorem static_cancellable (confluent : Confluent (Step θ)) (headed : θ.Headed)
    {f : String} (static : ¬θ.Defines f) : Cancellable θ f :=
  fun _ _ eqn => (static_app_ports confluent headed static rfl rfl eqn).2

/-- One checked way to certify an explicit injectivity grant, including
for a defined symbol. The receiving theory licenses a left-inverse rule. -/
def leftInverseRule (decoder f : String) : RewriteRule :=
  ⟨family decoder (family f (.var 0)), .var 0⟩

theorem cancellable_of_left_inverse {f decoder : String} (rule : θ.rule (leftInverseRule decoder f)) :
    Cancellable θ f := by
  intro x y eqn
  have undo (t : Term) : Conv θ (family decoder (family f t)) t := by
    simpa [leftInverseRule, inst, instantiate, lift_zero] using Conv.rule rule (fun _ => t)
  exact .trans _ _ _ (.symm _ _ (undo x)) (.trans _ _ _ (Conv.app (.refl _) eqn) (undo y))

/-- Equality reasons in the finite closure at a particular firing. A
projection carries the semantic capability of its head. -/
inductive EquationUse (θ : Theory) (σ : Nat → Term) (scope : List (Term × Term)) : Term → Term → Prop where
  | recorded {l r : Term} : (l,r) ∈ scope → EquationUse θ σ scope (inst σ l) (inst σ r)
  | ordinary {l r : Term} : Conv θ l r → EquationUse θ σ scope l r
  | symm {l r : Term} : EquationUse θ σ scope l r → EquationUse θ σ scope r l
  | trans {l m r : Term} : EquationUse θ σ scope l m → EquationUse θ σ scope m r → EquationUse θ σ scope l r
  | app {f g x y : Term} : EquationUse θ σ scope f g → EquationUse θ σ scope x y →
      EquationUse θ σ scope (.app f x) (.app g y)
  | project {f : String} {x y : Term} : Cancellable θ f →
      EquationUse θ σ scope (family f x) (family f y) → EquationUse θ σ scope x y

theorem EquationUse.sound {eqs : List (Term × Term)} {lhs l r T : Term} {σ : Nat → Term}
    (licensed : Licensed π θ lhs eqs) (typed : HasType π θ Γ (inst σ lhs) T)
    (trace : EquationUse θ σ eqs l r) : Conv θ l r := by
  induction trace with
  | recorded member => exact licensed σ Γ T typed _ member
  | ordinary eqn => exact eqn
  | symm _ ih => exact .symm _ _ ih
  | trans _ _ left right => exact .trans _ _ _ left right
  | app _ _ fn arg => exact Conv.app fn arg
  | project grant _ ih => exact grant _ _ ih

/-- The projected case `[x] via x p --> q`, where p : P a and q : Q a.
Here the captured index passes to a different family, requiring cancellation. -/
theorem projected_preserves_instance (confluent : Confluent (Step θ)) (headed : θ.Headed)
    (closed : θ.ClosedBodies) (types : θ.ClosedTypes) (formed : θ.FormedSignature π)
    {head base P Q p q a : String} (headDecl : θ.constType head = some (headType base P Q))
    (argDecl : θ.constType p = some (family P (.con a))) (rhsDecl : θ.constType q = some (family Q (.con a)))
    (cancel : Cancellable θ P) (σ : Nat → Term) (wf : WellFormedCtx π θ Γ) {T : Term}
    (typed : HasType π θ Γ (inst σ (indexedRule head p q).lhs) T) :
    HasType π θ Γ (inst σ (indexedRule head p q).rhs) T := by
  have redex : HasType π θ Γ (.app (family head (σ 0)) (.con p)) T := by
    simpa [indexedRule, inst, instantiate, lift_zero] using typed
  obtain ⟨equation, result⟩ := indexed_obligation confluent headed closed headDecl argDecl redex
  obtain ⟨_, sort⟩ := redex.app_correct closed types formed wf
  exact .conv (.con rhsDecl) (.trans _ _ _ (Conv.app (.refl _) (cancel _ _ equation)) result) sort

/-! A well-formed signature in which F computes away its argument, D
forwards to static Q, and the keep rewrite is actually installed. -/
namespace Control

abbrev A : Term := .con "A"
abbrev a : Term := .con "a"
abbrev b : Term := .con "b"
abbrev p : Term := .con "p"
abbrev q : Term := .con "q"
abbrev sortType : Term := .srt .type
abbrev familyType : Term := .pi A sortType

def collapse : RewriteRule := ⟨family "F" (.var 0), A⟩
def forward : RewriteRule := ⟨family "D" (.var 0), family "Q" (.var 0)⟩
abbrev keep : RewriteRule := indexedRule "keep" "p" "p"
def rules := [collapse, forward, keep]

def declarations (name : String) : Option Term :=
  if name = "A" then some sortType
  else if name = "a" ∨ name = "b" then some A
  else if name = "F" ∨ name = "D" ∨ name = "Q" then some familyType
  else if name = "p" then some (family "F" a)
  else if name = "q" then some (family "Q" a)
  else if name = "keep" then some (headType "A" "F" "F")
  else if name = "via" then some (headType "A" "F" "Q")
  else none

def world : Theory := ⟨declarations, fun _ => none, fun r => r ∈ rules⟩
private instance (r : RewriteRule) : Decidable (world.rule r) := inferInstanceAs (Decidable (r ∈ rules))
abbrev Typed := HasType LFProfile.standardLF world

theorem orthogonal : world.Orthogonal :=
  orthogonal_of_check rules (fun _ inList => inList) (fun _ => rfl) (by decide)

private theorem cr : Confluent (Step world) := confluent_of_orthogonal orthogonal
private theorem headed : world.Headed := orthogonal.leftAlgebraic.headed
private theorem closed : world.ClosedBodies := orthogonal.closedBodies
private theorem base {G : Ctx} : Typed G A sortType := .con rfl

private theorem family_formed {G : Ctx} {n : String} {x : Term}
    (entry : world.constType n = some familyType) (index : Typed G x A) :
    Typed G (family n x) sortType :=
  .app (bodyType := sortType) (.con entry) index

private theorem headType_formed {src tgt : String}
    (source : world.constType src = some familyType) (target : world.constType tgt = some familyType) :
    Typed [] (headType "A" src tgt) sortType := by
  apply HasType.pi (domainSort := .type) (codomainSort := .type) base
  · apply HasType.pi (domainSort := .type) (codomainSort := .type)
    · exact family_formed source (.var rfl)
    · exact family_formed target (.var rfl)
    · decide
  · decide

private theorem closedTypes : world.ClosedTypes := by
  intro n t h
  change declarations n = some t at h
  unfold declarations at h
  split_ifs at h <;> cases h <;> repeat constructor!

private theorem formed : world.FormedSignature LFProfile.standardLF := by
  intro n t h
  change declarations n = some t at h
  unfold declarations at h
  split_ifs at h <;> cases h
  · exact ⟨.kind,.sort rfl⟩
  · exact ⟨.type,base⟩
  · exact ⟨.kind,.pi (domainSort := .type) (codomainSort := .kind) base (.sort rfl) (by decide)⟩
  · exact ⟨.type,family_formed rfl (.con rfl)⟩
  · exact ⟨.type,family_formed rfl (.con rfl)⟩
  · exact ⟨.type,headType_formed rfl rfl⟩
  · exact ⟨.type,headType_formed rfl rfl⟩

private theorem rigid {n : String} (nF : n ≠ "F") (nD : n ≠ "D") (nK : n ≠ "keep") :
    ¬world.Defines n := by
  rintro (body | ⟨r, hr, h⟩)
  · exact body rfl
  · change r ∈ [collapse, forward, keep] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact nF (Option.some.inj h.symm)
    · exact nD (Option.some.inj h.symm)
    · exact nK (Option.some.inj h.symm)

theorem static_Q : Cancellable world "Q" := static_cancellable cr headed (rigid (by decide) (by decide) (by decide))

private theorem F_reduces (x : Term) : Conv world (family "F" x) A := by
  simpa [collapse, inst, instantiate, lift_zero] using
    Conv.rule (theory := world) (rule := collapse) (by decide) (fun _ => x)

private theorem D_forwards (x : Term) : Conv world (family "D" x) (family "Q" x) := by
  simpa [forward, inst, instantiate, lift_zero] using
    Conv.rule (theory := world) (rule := forward) (by decide) (fun _ => x)

/-- A defined symbol whose injectivity can actually be certified. -/
theorem defined_D_cancellable : world.Defines "D" ∧ Cancellable world "D" := by
  refine ⟨Or.inr ⟨forward,by decide,rfl⟩, ?_⟩
  intro x y eqn
  exact static_Q x y (.trans _ _ _ (.symm _ _ (D_forwards x)) (.trans _ _ _ eqn (D_forwards y)))

theorem indices_separate : ¬Conv world a b :=
  not_conv_of_normal cr
    (fun _ step => RootStep.not_of_rigid headed (rigid (n := "a") (by decide) (by decide) (by decide)) rfl step.con_inv)
    (fun _ step => RootStep.not_of_rigid headed (rigid (n := "b") (by decide) (by decide) (by decide)) rfl step.con_inv)
    (by decide)

theorem flexible_collision : Conv world (family "F" a) (family "F" b) ∧ ¬Cancellable world "F" := by
  have same : Conv world (family "F" a) (family "F" b) := .trans _ _ _ (F_reduces a) (.symm _ _ (F_reduces b))
  exact ⟨same,fun cancel => indices_separate (cancel _ _ same)⟩

private theorem applied (head target : String) (entry : world.constType head = some (headType "A" "F" target)) :
    Typed [] (.app (family head b) p) (family target b) := by
  have pAtB : Typed [] p (family "F" b) :=
    .conv (.con rfl) flexible_collision.1 (family_formed rfl (.con rfl))
  have partialHead : Typed [] (family head b) (.pi (family "F" b) (family target b)) :=
    .app (domain := A) (bodyType := .pi (family "F" (.var 0)) (family target (.var 1))) (.con entry) (.con rfl)
  exact .app (bodyType := family target b) partialHead pAtB

abbrev keepEquations : List (Term × Term) := [(family "F" a, family "F" (.var 0))]

/-- The extension from an empty scope to the equation recorded for this
particular family uses precisely the two protected operand typings. -/
theorem licensed_keep_scope : Licensed LFProfile.standardLF world keep.lhs keepEquations := by
  refine extend_scope Example.standardLF_functional cr headed closed (empty_scope keep.lhs)
    (AppSite.here keep.lhs) ?_
  intro σ G T typed _
  have redex : Typed G (.app (family "keep" (σ 0)) p) T := by
    simpa [keep, indexedRule, inst, instantiate, lift_zero] using typed
  obtain ⟨_, _, inner, _, _⟩ := redex.app_inv
  obtain ⟨_, _, fn, x, _⟩ := inner.app_inv
  have shape := type_of_const (declared := headType "A" "F" "F") (by rfl) fn
  obtain ⟨domain, _⟩ := Conv.pi_injective cr headed shape
  have xTyped : Typed G (σ 0) A := .conv x (.symm _ _ domain) base
  have keepTyped : Typed G (family "keep" (σ 0)) (.pi (family "F" (σ 0)) (family "F" (lift 1 0 (σ 0)))) :=
    .app (domain := A) (bodyType := .pi (family "F" (.var 0)) (family "F" (.var 1))) (.con rfl) xTyped
  exact ⟨_, by simpa [family, inst, instantiate, lift_zero] using keepTyped, .con rfl⟩

/-- Extending the same scope with the naked index equality fails at a
fully typed substitution. -/
theorem index_equation_unlicensed : ¬Licensed LFProfile.standardLF world keep.lhs [(a,.var 0)] := by
  intro licensed
  have eqn := licensed (fun _ => b) [] (family "F" b)
    (applied "keep" "F" rfl) (a,.var 0) (by simp)
  exact indices_separate (by simpa using eqn)

/-- Even allowing all sound equality reasons in the closure graph, its
recorded family equation cannot grant the false index equation. -/
theorem closure_separation :
    EquationUse world (fun _ => b) keepEquations (family "F" a) (family "F" b) ∧
    ¬EquationUse world (fun _ => b) keepEquations a b := by
  constructor
  · exact .recorded (l := family "F" a) (r := family "F" (.var 0)) (by simp [keepEquations])
  · intro trace
    exact indices_separate (trace.sound licensed_keep_scope (applied "keep" "F" rfl))

private theorem unary_inversion {Γ : Ctx} {name : String} {x T : Term}
    (entry : world.constType name = some familyType) (typed : Typed Γ (family name x) T) :
    Typed Γ x A ∧ Conv world sortType T := by
  obtain ⟨dom, body, fn, arg, result⟩ := typed.app_inv
  obtain ⟨domain, range⟩ := Conv.pi_injective cr headed (type_of_const entry fn)
  exact ⟨.conv arg (.symm _ _ domain) base,
         .trans _ _ _ (range.subst closed 0 x) result⟩

/-- The installed collapsing rule, forwarding rule and dependent keep rule
all preserve typing for *every* substitution instance. -/
theorem rules_preserve : world.RulesPreserveTypes LFProfile.standardLF := by
  intro r σ Γ T member wf typed
  change r ∈ [collapse, forward, keep] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · have t : Typed Γ (family "F" (σ 0)) T := by simpa [collapse, family, inst, instantiate, lift_zero] using typed
    obtain ⟨_, result⟩ := unary_inversion (by rfl) t
    obtain ⟨_, sort⟩ := t.app_correct closed closedTypes formed wf
    exact .conv base result sort
  · have t : Typed Γ (family "D" (σ 0)) T := by simpa [forward, family, inst, instantiate, lift_zero] using typed
    obtain ⟨x, result⟩ := unary_inversion (by rfl) t
    obtain ⟨_, sort⟩ := t.app_correct closed closedTypes formed wf
    have rhs : Typed Γ (family "Q" (σ 0)) T := .conv (family_formed rfl x) result sort
    simpa [forward, family, inst, instantiate, lift_zero] using rhs
  · exact keep_preserves_instance cr headed closed closedTypes formed
      (head := "keep") (base := "A") (P := "F") (a := "a") (p := "p") rfl rfl σ wf typed

theorem subject_reduction {Γ : Ctx} {t u T : Term} (wf : WellFormedCtx LFProfile.standardLF world Γ)
    (typed : Typed Γ t T) (step : Step world t u) : Typed Γ u T :=
  typePreservation cr headed closed closedTypes formed (fun _ _ _ h => by cases h) rules_preserve wf typed step

/-- An installed rule really fires in a closed example where a and b are
distinct and its RHS uses a nontrivial conversion. -/
theorem keep_at_b :
    Typed [] (.app (family "keep" b) p) (family "F" b) ∧
    Step world (.app (family "keep" b) p) p ∧ Typed [] p (family "F" b) := by
  have redex := applied "keep" "F" rfl
  refine ⟨redex, Step.root (.rule (rule := keep) (fun _ => b) (by decide)), ?_⟩
  exact keep_preserves_instance cr headed closed closedTypes formed
    (head := "keep") (base := "A") (P := "F") (a := "a") (p := "p") rfl rfl (fun _ => b) .nil redex

/-- Using the same equation to transport an arbitrary family Q would make
a well-typed redex step to an RHS which does not have its type. -/
theorem projected_rule_fails :
    Typed [] (.app (family "via" b) p) (family "Q" b) ∧ ¬Typed [] q (family "Q" b) := by
  refine ⟨applied "via" "Q" rfl, ?_⟩
  intro typed
  have eqn : Conv world (family "Q" a) (family "Q" b) :=
    type_of_const (name := "q") (by rfl) typed
  exact indices_separate (static_Q a b eqn)

end Control
end Mettapedia.Logic.TierZero.Adequacy.DeduktiScopedObligations
