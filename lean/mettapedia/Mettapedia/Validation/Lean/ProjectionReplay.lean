module

public import Mettapedia.Validation.Lean.LiteralFamilies
public import Mettapedia.Validation.Lean.ClosedLets
public import Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics
public import Mettapedia.Languages.Lean.Spec.LevelEquality
public import Mettapedia.Languages.Lean.Spec.TelescopeBeta
public import Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit
public import Mettapedia.Validation.Lean.AsWritten

/-!
# Reading the evidence for declarations

`readProof` reads a graph of steps that has to derive a judgment. The steps of the core calculus follow its
rules.

A projection supplies the argument that is projected, the formation of its type at the type former's declared
sort, and the evidence that the constructor's declared type needs when it is walked literally: a proof that a
dependent field is a proposition (when the structure may be one) and the field type's sort. A projection of a
constructor application supplies one typing per constructor argument. All field positions and the
substitutions at earlier fields are determined here. The ordered premises also produce the derivation from
which a receipt is written.

Literal steps are closed: the typing of a natural-number or string literal, its one-constructor expansion, and
an operation of the kernel's literal arithmetic on two literals, whose value is computed here. Literal typing
and expansion need `Nat` to be the Prelude's inductive type with `Nat.zero : Nat` and `Nat.succ : Nat → Nat`
(and a declared `String` whose constructor form is typed); an operation needs its defining equations to hold
in the environment (`LiteralAdmission.check`), so no constant is trusted by its name. The equations are checked
where they are needed first, and the proof is kept with the history (`Known`).

`license` reads the evidence for a declaration. Its result proves what the declaration must satisfy in the
history before it (`Licensed`), and only with that proof a declaration enters a history (`Prefix.extend`).

What was read stays (`Known`): the laws of literal operations, and the judgments of the last graphs, which
later graphs may cite. Their terms, and those of the graph that is read, share their parts (`SharedTerms`,
`Reading`).
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.ProjectionReplay

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.ProjDerive
open Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics (WalkTrace ArgTrace LitWalk)
open DerivationReplay (Evidence ReadGraphWith readGraphCache)
open SharedTerms
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit (SpecInductAdmitted admitInductWithBudget
  admitInductWithBudget_sound projAdmittedEntryOfDeclWithSpec specExprWithinSize)
open Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit (InductAdmitError)
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission (arenaAxiomPolicy exportMatchesQuot)

open Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSemantics
open NatLitArith (natE zeroE succC succE litE app2 binTy)

attribute [local instance] sameTerm

variable {h : History} {u : Nat} {Γ : List Expr}

/-! ## The steps of the core calculus -/

/-- The type of a variable moves over the entries inside it, and over itself. -/
private theorem variable_typed {i : Nat} {A : Expr} (found : Γ[i]? = some A) :
    Equal h u Γ (.bvar i) (.bvar i) (A.liftN (i + 1)) := .bvar (by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp found
  have inner := (LocalTyLookup.zeroC (Γ := (Γ.drop (i + 1)).map .cdecl) (ty := Γ[i])).prepend
    ((Γ.take i).map .cdecl)
  rw [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt bound), Nat.zero_add,
    ← List.map_cons, ← List.map_append, ← List.drop_eq_getElem_cons bound,
    List.take_append_drop, Expr.liftN_liftN_merge _ _ _ _ _ (Nat.le_refl _) (Nat.zero_le _),
    Nat.add_comm] at inner
  exact inner)

private def sameLevels : (ls ms : List VLevel) → Option (PLift (List.Forall₂ (· ≈ ·) ls ms))
  | [], [] => some ⟨.nil⟩
  | l :: ls, m :: ms =>
    if eq : l ≈ m then (sameLevels ls ms).map fun ⟨rest⟩ => ⟨.cons eq rest⟩ else none
  | _, _ => none

/-- An equation that the history declares, at all levels. -/
private structure Declared (h : History) where
  uvars : Nat
  left : Expr
  right : Expr
  type : Expr
  holds : ∀ {u : Nat} {Γ : List Expr} {ls : List VLevel}, (∀ l ∈ ls, l.WF u) → ls.length = uvars →
    Equal h u Γ (left.instL ls) (right.instL ls) (type.instL ls)

/-- The `j`-th equation of the declaration `i`. A definition has one: it unfolds. -/
private def equation (known : Known h) (i j : Nat) : Option (Declared h) :=
  match he : known.entries[i]? with
  | none => none
  | some entry =>
    match hj : entry.equations[j]? with
    | some df =>
      if allowed : eqAllowed .safe df then
        have mem : specEqsOfProjHistory h df := List.mem_flatMap.mpr
          ⟨entry, known.entries_eq ▸ Array.mem_toList_iff.mpr (Array.mem_of_getElem? he),
            List.mem_of_getElem? hj⟩
        have wf := known.wellFormed.equations df mem
        some ⟨df.uvars, df.lhs, df.rhs, df.type,
          .extra mem allowed wf.2.2.2.1 wf.2.2.2.2.1 wf.2.2.2.2.2⟩
      else none
    | none =>
      match j, entry.constInfos with
      | 0, [named] =>
        match found : known.env.lookup named.name with
        | none => none
        | some ci =>
          match hv : ci.deltaValue? with
          | none => none
          | some value =>
            if allowed : constAllowed .safe ci then
              have found := known.lookup found
              have wf := (known.wellFormed.constants named.name ci found).2
              some ⟨ci.uvars, .const named.name (VLevel.params ci.uvars), value, ci.type,
                fun levels number => by
                  rw [Expr.instL, VLevel.inst_map_id number]
                  exact .delta found allowed hv wf.1 (wf.2 value hv).2 levels number⟩
            else none
      | _, _ => none

private theorem weakened (known : Known h) {Γ : List Term} {k : Nat} {a b T : Expr} (fits : k ≤ Γ.length)
    (e : Equal h u (exprs (Γ.drop k)) a b T) :
    Equal h u (exprs Γ) (a.liftN k) (b.liftN k) (T.liftN k) := by
  rw [exprs, List.map_drop] at e
  exact e.weaken known.closed (by simpa using fits)

/-- A judgment of the scope without its `k` innermost entries, at the whole scope. -/
private def Shared.weaken (known : Known h) (Γ : List Term) (k : Nat) (fits : k ≤ Γ.length)
    (e : Shared h u (exprs (Γ.drop k))) : Read h u (Shared h u (exprs Γ)) := do
  if all : k = 0 then return cast (by rw [all, List.drop_zero]) e
  let ⟨a, ha⟩ ← onTable (lift k e.left)
  let ⟨b, hb⟩ ← if same : e.right.expr = e.left.expr then pure ⟨a, by rw [ha, same]⟩
    else onTable (lift k e.right)
  let ⟨T, hT⟩ ← onTable (lift k e.type)
  return ⟨a, b, T, e.deriv.map (.weak k), by
    rw [ha, hb, hT]; exact weakened known fits e.valid⟩

/-! ## A function at all of its arguments -/

/-- The domains of a function that is read at the scope `Γ`, outermost first, and the scope of its
body. -/
private structure DomainsRead (h : History) (u : Nat) (Γ : List Term) where
  types : List Term
  scope : List Term
  valid : Domains true .strictNeverZero (specEnvOfProjHistory h) (specEqsOfProjHistory h) u .safe
    (exprs Γ) (exprs types) (exprs scope)

private def readDomains (child : (Δ : List Term) → Nat → Read h u (Shared h u (exprs Δ))) :
    (Γ : List Term) → List Nat → Read h u (DomainsRead h u Γ)
  | Γ, [] => return ⟨[], Γ, .nil⟩
  | Γ, i :: is => do
    let a ← child Γ i
    let some ⟨_, sorted⟩ := a.type.level? | failure
    let some ⟨typed⟩ := a.reflexive | failure
    let rest ← readDomains child (a.left :: Γ) is
    return ⟨a.left :: rest.types, rest.scope, .cons (sorted ▸ typed) rest.valid⟩

/-- Arguments of the types `As`, in which the earlier arguments `σ` are put in. -/
private structure ArgumentsRead (h : History) (u : Nat) (Γ : List Expr) (k : Nat)
    (σ As : List Term) where
  terms : List Term
  valid : Arguments true .strictNeverZero (specEnvOfProjHistory h) (specEqsOfProjHistory h) u .safe Γ k
    (exprs σ) (exprs As) (exprs terms)

private def readArguments (child : Nat → Read h u (Shared h u Γ)) (k : Nat) :
    (σ As : List Term) → List Nat → Read h u (ArgumentsRead h u Γ k σ As)
  | _, [], [] => return ⟨[], .nil⟩
  | σ, A :: As, i :: is => do
    let a ← child i
    let ⟨B, hB⟩ ← onTable (substAll A σ k)
    let some ⟨typed⟩ := a.expect a.left a.left B | failure
    let rest ← readArguments child k (a.left :: σ) As is
    return ⟨a.left :: rest.terms, .cons (hB ▸ typed) rest.valid⟩
  | _, _, _ => failure

/-- No derivation is kept: the theory of the receipts knows only one argument at a time. -/
private def readBetas (known : Known h) (Γ : List Term)
    (child : (Δ : List Term) → Nat → Read h u (Shared h u (exprs Δ)))
    (k : Nat) (domains : List Nat) (body : Nat) (args : List Nat) :
    Read h u (Shared h u (exprs Γ)) := do
  if fits : k ≤ Γ.length then
    let As ← readDomains child (Γ.drop k) domains
    let b ← child As.scope body
    let some ⟨typed⟩ := b.reflexive | failure
    let as ← readArguments (child Γ) k [] As.types args
    let ⟨f, hf⟩ ← onTable (lamTel As.types b.left)
    let ⟨g, hg⟩ ← onTable (lift k f)
    let ⟨l, hl⟩ ← onTable (appN g as.terms)
    let σ := as.terms.reverse
    let ⟨r, hr⟩ ← onTable (substAll b.left σ k)
    let ⟨T, hT⟩ ← onTable (substAll b.type σ k)
    return ⟨l, r, T, none, by
      have domains := As.valid
      rw [exprs, List.map_drop] at domains
      rw [hl, hg, hf, hr, hT, List.map_reverse]
      exact .betas known.closed (by simpa using fits) domains typed as.valid⟩
  else failure

private def coreStep (Γ : List Term)
    (child : (Δ : List Term) → Nat → Read h u (Shared h u (exprs Δ))) (op : DerivationReplay.Step) :
    Read h u (Shared h u (exprs Γ)) := do
  let known ← getKnown
  match op with
  | .var i =>
    match found : Γ[i]? with
    | none => failure
    | some A =>
      let ⟨x, hx⟩ ← onTable (bvar i)
      let ⟨T, hT⟩ ← onTable (lift (i + 1) A)
      return ⟨x, x, T, known.derivation fun _ => .bvar i T.expr, by
        rw [hx, hT]; exact variable_typed (by rw [List.getElem?_map, found]; rfl)⟩
  | .sortEq l m =>
    if ok : l.WF u ∧ m.WF u ∧ l ≈ m then
      let ⟨a, ha⟩ ← onTable (sort l)
      let ⟨b, hb⟩ ← onTable (sort m)
      let ⟨T, hT⟩ ← onTable (sort (.succ l))
      return ⟨a, b, T, known.derivation fun _ => .sortDF l m, by
        rw [ha, hb, hT]; exact .sortDF ok.1 ok.2.1 ok.2.2⟩
    else failure
  | .const c ls ms =>
    match found : known.env.lookup c with
    | none => failure
    | some ci =>
      if ok : constAllowed .safe ci ∧ (∀ l ∈ ls, l.WF u) ∧ (∀ l ∈ ms, l.WF u) ∧
          ls.length = ci.uvars then
        let some ⟨same⟩ := sameLevels ls ms | failure
        let ⟨a, ha⟩ ← onTable (const c ls)
        let ⟨b, hb⟩ ← onTable (const c ms)
        let ⟨T, hT⟩ ← onTable (atLevels (c, 0) ci.type ls)
        return ⟨a, b, T, known.derivation fun _ => .constDF c ci.uvars ci.type ls ms, by
          rw [ha, hb, hT]; exact constant_typed known found ok same⟩
      else failure
  | .defeq i j ls =>
    let some eq := equation known i j | failure
    if ok : (∀ l ∈ ls, l.WF u) ∧ ls.length = eq.uvars then
      let name := Lean.Name.num .anonymous i
      let ⟨a, ha⟩ ← onTable (atLevels (name, 3 * j) eq.left ls)
      let ⟨b, hb⟩ ← onTable (atLevels (name, 3 * j + 1) eq.right ls)
      let ⟨T, hT⟩ ← onTable (atLevels (name, 3 * j + 2) eq.type ls)
      return ⟨a, b, T, known.derivation fun _ => .equation eq.uvars eq.left eq.right eq.type ls, by
        rw [ha, hb, hT]; exact eq.holds ok.1 ok.2⟩
    else failure
  | .symm i =>
    let a ← child Γ i
    return ⟨a.right, a.left, a.type, a.deriv.map (.symm a.left.expr a.right.expr a.type.expr),
      .symm a.valid⟩
  | .trans i j =>
    let a ← child Γ i
    let b ← child Γ j
    let some ⟨p⟩ := b.expect a.right b.right a.type | failure
    return ⟨a.left, b.right, a.type, do
      return .trans a.left.expr a.right.expr b.right.expr a.type.expr (← a.deriv) (← b.deriv),
      .trans a.valid p⟩
  | .app i j =>
    let f ← child Γ i
    let some ⟨(A, B), product⟩ := f.type.product? | failure
    let a ← child Γ j
    let some ⟨q⟩ := a.expect a.left a.right A | failure
    let ⟨l, hl⟩ ← onTable (app f.left a.left)
    let ⟨r, hr⟩ ← if same : f.right.expr = f.left.expr ∧ a.right.expr = a.left.expr then
        pure ⟨l, by rw [hl, same.1, same.2]⟩
      else onTable (app f.right a.right)
    let ⟨T, hT⟩ ← onTable (inst B a.left)
    return ⟨l, r, T, do
      return .appDF f.left.expr f.right.expr a.left.expr a.right.expr A.expr B.expr (← f.deriv)
        (← a.deriv), by rw [hl, hr, hT]; exact .appDF (product ▸ f.valid) q⟩
  | .lam i j =>
    let a ← child Γ i
    let some ⟨s, sorted⟩ := a.type.level? | failure
    let b ← child (a.left :: Γ) j
    let ⟨l, hl⟩ ← onTable (lam a.left b.left)
    let ⟨r, hr⟩ ← if same : a.right.expr = a.left.expr ∧ b.right.expr = b.left.expr then
        pure ⟨l, by rw [hl, same.1, same.2]⟩
      else onTable (lam a.right b.right)
    let ⟨T, hT⟩ ← onTable (forallE a.left b.type)
    return ⟨l, r, T, do
      return .lamDF a.left.expr a.right.expr b.left.expr b.right.expr b.type.expr s (← a.deriv)
        (← b.deriv), by rw [hl, hr, hT]; exact .lamDF (sorted ▸ a.valid) b.valid⟩
  | .pi i j =>
    let a ← child Γ i
    let some ⟨s, sorted⟩ := a.type.level? | failure
    let b ← child (a.left :: Γ) j
    let some ⟨s', sorted'⟩ := b.type.level? | failure
    let ⟨l, hl⟩ ← onTable (forallE a.left b.left)
    let ⟨r, hr⟩ ← if same : a.right.expr = a.left.expr ∧ b.right.expr = b.left.expr then
        pure ⟨l, by rw [hl, same.1, same.2]⟩
      else onTable (forallE a.right b.right)
    let ⟨T, hT⟩ ← onTable (sort (.imax s s'))
    return ⟨l, r, T, do
      return .forallEDF a.left.expr a.right.expr b.left.expr b.right.expr s s' (← a.deriv)
        (← b.deriv), by rw [hl, hr, hT]; exact .forallEDF (sorted ▸ a.valid) (sorted' ▸ b.valid)⟩
  | .conv i j =>
    let a ← child Γ i
    let some ⟨s, sorted⟩ := a.type.level? | failure
    let b ← child Γ j
    let some ⟨q⟩ := b.expect b.left b.right a.left | failure
    return ⟨b.left, b.right, a.right, do
      return .defeqDF a.left.expr a.right.expr b.left.expr b.right.expr s (← a.deriv) (← b.deriv),
      .defeqDF (sorted ▸ a.valid) q⟩
  | .beta i j =>
    let a ← child Γ j
    let some ⟨p⟩ := a.reflexive | failure
    let b ← child (a.type :: Γ) i
    let some ⟨q⟩ := b.reflexive | failure
    let ⟨f, hf⟩ ← onTable (lam a.type b.left)
    let ⟨l, hl⟩ ← onTable (app f a.left)
    let ⟨r, hr⟩ ← onTable (inst b.left a.left)
    let ⟨T, hT⟩ ← onTable (inst b.type a.left)
    return ⟨l, r, T, do
      return .beta a.type.expr b.left.expr a.left.expr b.type.expr (← b.deriv) (← a.deriv), by
        rw [hl, hf, hr, hT]; exact .beta q p⟩
  | .eta i =>
    let f ← child Γ i
    let some ⟨(A, B), product⟩ := f.type.product? | failure
    let some ⟨p⟩ := f.reflexive | failure
    let ⟨g, hg⟩ ← onTable (lift 1 f.left)
    let ⟨x, hx⟩ ← onTable (bvar 0)
    let ⟨b, hb⟩ ← onTable (app g x)
    let ⟨l, hl⟩ ← onTable (lam A b)
    return ⟨l, f.left, f.type, f.deriv.map (.eta A.expr B.expr f.left.expr), by
      rw [hl, hb, hg, hx, product]; exact .eta (product ▸ p)⟩
  | .proofIrrel i j k =>
    let a ← child Γ i
    let some ⟨p⟩ := a.reflexive | failure
    let some ⟨.zero, sorted⟩ := a.type.level? | failure
    let x ← child Γ j
    let y ← child Γ k
    let some ⟨q⟩ := x.expect x.left x.left a.left | failure
    let some ⟨r⟩ := y.expect y.left y.left a.left | failure
    return ⟨x.left, y.left, a.left, do
      return .proofIrrel a.left.expr x.left.expr y.left.expr (← a.deriv) (← x.deriv) (← y.deriv),
      .proofIrrel (sorted ▸ p) q r⟩
  | .weak k j =>
    if fits : 0 < k ∧ k ≤ Γ.length then
      Shared.weaken known Γ k fits.2 (← child (Γ.drop k) j)
    else failure
  | .betas k domains body args =>
    guard (!domains.isEmpty)
    readBetas known Γ child k domains body args

/-- A literal walk of a declared telescope over arguments: each type met is a
product. When the walk is guarded and a step's body depends on its bound
variable, the next proof shows that the step's domain is a proposition. -/
private structure Walk (h : History) (u : Nat) (Γ : List Expr)
    (guarded : Bool) (args : List Expr) (start : Expr) where
  stop : Expr
  props : Option (List (Option ProjDeriv))
  rest : List (Entry h u Γ)
  trace : WalkTrace guarded (specEnvOfProjHistory h) (specEqsOfProjHistory h) u
    (Γ.map LocalDecl.cdecl) args start stop

private def walk (guarded : Bool) : (args : List Expr) → (t : Expr) → List (Entry h u Γ) →
    Option (Walk h u Γ guarded args t)
  | [], t, steps => some ⟨t,some [],steps,WalkTrace.nil⟩
  | arg :: args, .forallE a b, steps => do
    let ⟨(extra,rest),checked⟩ ←
      (show Option { _out : Option (Option ProjDeriv) × List (Entry h u Γ) //
          guarded = true → b.hasLooseBVar 0 = true → Equal h u Γ a a (.sort .zero) } from do
        if need : guarded = true ∧ b.hasLooseBVar 0 = true then
          let e :: rest := steps | none
          let some ⟨q⟩ := e.expect a a (.sort .zero) | none
          return ⟨(e.deriv.map some,rest),fun _ _ => q⟩
        else
          return ⟨(some none,steps),fun g dep => (need ⟨g,dep⟩).elim⟩)
    let w ← walk guarded args (b.inst arg) rest
    return ⟨w.stop,do return (← extra) :: (← w.props),w.rest,WalkTrace.cons rfl checked w.trace⟩
  | _ :: _, _, _ => none

/-- A literal walk of a constructor's declared type over its arguments, each
argument typed at its step's domain by the next proof. -/
private structure ArgWalk (h : History) (u : Nat) (Γ : List Expr)
    (args : List Expr) (start : Expr) where
  stop : Expr
  derivs : Option (List ProjDeriv)
  trace : ArgTrace (specEnvOfProjHistory h) (specEqsOfProjHistory h) u
    (Γ.map LocalDecl.cdecl) args start stop

private def argWalk : (args : List Expr) → (t : Expr) → List (Entry h u Γ) →
    Option (ArgWalk h u Γ args t)
  | [], t, [] => some ⟨t,some [],ArgTrace.nil⟩
  | arg :: args, .forallE a b, e :: rest => do
    let some ⟨q⟩ := e.expect arg arg a | none
    let w ← argWalk args (b.inst arg) rest
    return ⟨w.stop,do return (← e.deriv) :: (← w.derivs),ArgTrace.cons rfl q w.trace⟩
  | _, _, _ => none

private def record (tn : Lean.Name) (r : Check.StructRec) : StructInfoRecord :=
  ⟨tn,r.ctorNm,r.indU,r.nP,r.nI,r.nF,r.ctorTy,r.lT,r.isRec⟩

private theorem field_valid {tn : Lean.Name} {r : Check.StructRec}
    {i : Nat} {ls : List VLevel} {ps indices : List Expr} {s t fieldType body : Expr}
    {fl : VLevel}
    (found : Check.structRec? (specEnvOfProjHistory h) tn = some r)
    (sorts : ls.length = r.indU ∧ ls.length = r.ctorU ∧ (∀ l ∈ ls, l.WF u) ∧
      r.ctorTy.LevelWF r.ctorU)
    (sizes : i < r.nF ∧ ps.length = r.nP ∧ indices.length = r.nI)
    (typed : Equal h u Γ ((Expr.const tn ls).appN (ps ++ indices))
      ((Expr.const tn ls).appN (ps ++ indices)) (.sort (r.lT.inst ls)))
    (eq : Equal h u Γ s t ((Expr.const tn ls).appN (ps ++ indices)))
    (params : Walk h u Γ false ps (r.ctorTy.instL ls))
    (fields : Walk h u Γ (!levelNeverZero (r.lT.inst ls))
      ((List.range i).map fun j => .proj tn j s) params.stop)
    (stop : fields.stop = .forallE fieldType body)
    (field : Equal h u Γ fieldType fieldType (.sort fl))
    (allow : projFieldAllowed .strictNeverZero (r.lT.inst ls) fl) :
    Equal h u Γ (.proj tn i s) (.proj tn i t) fieldType := by
  obtain ⟨nN,names,isRefl,iu,cu,hi,hc,hΓT,hΔC⟩ := Check.structRec?_sound found
  obtain ⟨ty,domains,bodies,ht,hd,hb,h0,he,hpi,hinst,_,hg⟩ :=
    LitWalk.append params.trace fields.trace
  simp only [sizes.2.1,List.length_map,List.length_range] at ht hd hb he
  refine .projDF rfl hi hc hΓT hΔC sizes.1 sizes.2.1 sizes.2.2 sorts.1 sorts.2.1 sorts.2.2.1
    sorts.2.2.2 typed eq ht hd hb h0
    (fun k => hpi ⟨k.val,by simp [sizes.2.1,k.isLt]⟩)
    (fun k => hinst ⟨k.val,by simp [sizes.2.1,k.isLt]⟩) ?_ (he.trans (congrArg some stop))
    field allow
  intro k ge possibly dep
  have guard : (!levelNeverZero (r.lT.inst ls)) = true := by
    cases heq : levelNeverZero (r.lT.inst ls)
    · rfl
    · exact (possibly (isNeverZero_of_levelNeverZero heq)).elim
  exact hg ⟨k.val,by simp [sizes.2.1,k.isLt]⟩ (by simpa [sizes.2.1] using ge) guard dep

/-- A projection: the structure type's proof at the type former's declared
sort, the receiver's proof, then (in `steps`) the propositionality proofs of
the dependent fields in walk order, when the structure may be a proposition,
and the field type's sort. -/
private def projectField (known : Known h) (i : Nat) (st s : Entry h u Γ)
    (steps : List (Entry h u Γ)) : Option (Entry h u Γ) := do
  let (.const tn ls,args) := Check.spine s.type [] | none
  match found : Check.structRec? known.env tn with
  | none => none
  | some r =>
    let some ⟨typed⟩ := st.expect s.type s.type (.sort (r.lT.inst ls)) | none
    let ps := args.take r.nP
    let indices := args.drop r.nP
    if sizes : i < r.nF ∧ ps.length = r.nP ∧ indices.length = r.nI then
      if sorts : ls.length = r.indU ∧ ls.length = r.ctorU ∧
          (∀ l ∈ ls, l.WF u) ∧ r.ctorTy.LevelWF r.ctorU then
        if target : s.type = (Expr.const tn ls).appN (ps ++ indices) then
          let params ← walk false ps (r.ctorTy.instL ls) []
          let fields ← walk (!levelNeverZero (r.lT.inst ls))
            ((List.range i).map fun j => .proj tn j s.left) params.stop steps
          let [t] := fields.rest | none
          match stop : fields.stop with
          | .forallE a b =>
            let .sort fl := t.type | none
            let some ⟨field⟩ := t.expect a a (.sort fl) | none
            let ⟨proof,allow⟩ ←
              (show Option { _proof : Option ProjDeriv //
                  projFieldAllowed .strictNeverZero (r.lT.inst ls) fl } from do
                if yes : levelNeverZero (r.lT.inst ls) = true then
                  let nz ← buildNeverZero? (r.lT.inst ls)
                  return ⟨(do
                      let (dT, dS, dF) := (← st.deriv, ← s.deriv, ← t.deriv)
                      return .projEq (record tn r) i ls ps indices s.left s.right fl a b dT dS dF nz),
                    .inl (isNeverZero_of_levelNeverZero yes)⟩
                else if prop : fl ≈ .zero then
                  return ⟨(do
                      let (dT, dS, dF) := (← st.deriv, ← s.deriv, ← t.deriv)
                      return .projEqProp (record tn r) i ls ps indices s.left s.right fl a b dT dS
                        (← fields.props) dF),.inr prop⟩
                else none)
            return ⟨.proj tn i s.left,.proj tn i s.right,a,proof,
              field_valid (known.env_eq ▸ found) sorts sizes (target ▸ typed) (target ▸ s.valid)
                params fields stop field allow⟩
          | _ => none
        else none
      else none
    else none

/-- A projection of a constructor application: the projection's typing, the
field's typing, and one typing per constructor argument along the
constructor's declared type, walked literally. -/
private def projectCtor (known : Known h) (p v : Entry h u Γ) (argProofs : List (Entry h u Γ)) :
    Option (Entry h u Γ) := do
  let .proj tn i s := p.left | none
  let (.const _ ls,args) := Check.spine s [] | none
  match found : Check.structRec? known.env tn with
  | none => none
  | some r =>
    let lhs := Expr.proj tn i ((Expr.const r.ctorNm ls).appN args)
    let some ⟨de⟩ := p.expect lhs lhs p.type | none
    let some ⟨dv⟩ := v.expect v.left v.left p.type | none
    if ok : i < r.nF ∧ args.length = r.nP + r.nF ∧ args[r.nP + i]? = some v.left ∧
        ls.length = r.ctorU then
      let w ← argWalk args (r.ctorTy.instL ls) argProofs
      return ⟨lhs,v.left,p.type,(do
          let derivs ← w.derivs
          return .projBeta (record tn r) i ls (args.take r.nP) (args.drop r.nP) v.left p.type
            (derivs.take r.nP) (derivs.drop r.nP) (← p.deriv) (← v.deriv)), by
          obtain ⟨_,_,_,_,_,hi,hc,hΓT,hΔC⟩ := Check.structRec?_sound (known.env_eq ▸ found)
          obtain ⟨aTys,doms,bodies,hlen,hdl,hbl,h0,_,hlit,hnext,htyped⟩ := w.trace
          rw [ok.2.1] at hlen hdl hbl
          have fit (k : Fin (r.nP + r.nF)) : k.val < args.length := by
            rw [ok.2.1]; exact k.isLt
          exact .projBeta rfl hi hc hΓT hΔC ok.2.2.2 ok.1 ok.2.1 ok.2.2.1 hlen hdl hbl h0
            (fun k => hlit ⟨k.val,fit k⟩) (fun k => hnext ⟨k.val,fit k⟩)
            (fun k => htyped ⟨k.val,fit k⟩) de dv⟩
    else none

private def expandStruct (known : Known h) (e a : Entry h u Γ) : Option (Entry h u Γ) := do
  let (.const tn ls,ps) := Check.spine e.type [] | none
  match found : Check.structRec? known.env tn with
  | none => none
  | some r =>
    let T := (Expr.const tn ls).appN ps
    let rhs := Check.etaExpand tn r.ctorNm ls ps r.nF e.left
    let some ⟨de⟩ := e.expect e.left e.left T | none
    let some ⟨da⟩ := a.expect rhs rhs T | none
    if ok : r.nI = 0 ∧ r.isRec = false ∧ ps.length = r.nP ∧ ls.length = r.indU then
      return ⟨e.left,rhs,T,
        do return .structEta (record tn r) ls ps e.left (← e.deriv) (← a.deriv), by
        obtain ⟨_,_,_,_,_,hi,hc,hΓT,hΔC⟩ := Check.structRec?_sound (known.env_eq ▸ found)
        rw [ok.1,ok.2.1] at hi
        rw [ok.1,Nat.add_zero] at hΓT
        exact .structEta rfl hi hc hΓT hΔC ok.2.2.2 ok.2.2.1 de da⟩
    else none

/-! ## Literals and the kernel's arithmetic on them -/

/-- A declared `String` usable in safe definitions, and the constructor form of `s` typed at it. The
types of the constants in this form fit literally, so the checker needs no equation. -/
private def strSetting (known : Known h) (u : Nat) (Γ : List Expr) (s : String) :
    Option (PLift ((∃ ci, (specEnvOfProjHistory h).lookup stringName = some ci ∧
        constAllowed .safe ci) ∧
      Equal h u Γ (strLitToConstructor s) (strLitToConstructor s) (.const stringName []))) :=
  match found : known.env.lookup stringName with
  | none => none
  | some ci =>
    if ok : constAllowed .safe ci ∧ Check.check true .strictNeverZero known.env [] [] u .safe
        (checkerFuel + 4 * s.length) (Γ.map LocalDecl.cdecl) (strLitToConstructor s)
        (strLitToConstructor s) (.const stringName []) = true then
      have typed := Check.check_sound (eqs := specEqsOfProjHistory h) (arithL := [])
        (fun _ hd => (List.not_mem_nil hd).elim)
        (fun _ ho => (List.not_mem_nil ho).elim) ok.2
      some ⟨⟨ci, known.lookup found, ok.1⟩, by rwa [known.env_eq] at typed⟩
    else none

/-- The kernel's operations on literals that the Prelude defines by structural recursion,
by their packet spelling. -/
private def natOpOf : String → Option NatLitArith.NatOp
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "pow" => some .pow
  | "shiftLeft" => some .shiftLeft
  | "beq" => some .beq
  | "ble" => some .ble
  | _ => none

/-- The export derivation of an operation's literal instance. -/
private def natOpDeriv : NatLitArith.NatOp → Nat → Nat → ProjDeriv
  | .add, m, n => .natAddEq `Nat.add m n
  | .sub, m, n => .natSubEq `Nat.sub m n
  | .mul, m, n => .natMulEq `Nat.mul m n
  | .pow, m, n => .natPowEq `Nat.pow m n
  | .shiftLeft, m, n => .natShlEq `Nat.shiftLeft m n
  | .beq, m, n => .natBeqEq `Nat.beq `Bool `Bool.true `Bool.false m n
  | .ble, m, n => .natBleEq `Nat.ble `Bool `Bool.true `Bool.false m n

/-- The steps about one literal: its typing, and its constructor form. -/
private def literal (known : Known h) (u : Nat) (Γ : List Expr) :
    Step → Option (Entry h u Γ)
  | .natLit n => do
    let ⟨⟨hnat, hz, hs⟩⟩ ← natSetting known u Γ
    return ⟨.lit (.natVal n), .lit (.natVal n), NatLitArith.natE, some (.natLitRefl n),
      NatLitArith.lit_refl rfl hnat hz hs n⟩
  | .natExpand n => do
    let ⟨⟨hnat, hz, hs⟩⟩ ← natSetting known u Γ
    return ⟨.lit (.natVal n), natLitToConstructor n, NatLitArith.natE,
      some (match n with | 0 => .natLitZero | k + 1 => .natLitSucc k),
      NatLitArith.lit_ctor rfl hnat hz hs n⟩
  | .strLit str => do
    let ⟨⟨declared, ctor⟩⟩ ← strSetting known u Γ str
    have e := TypedDefEq.strLitDF rfl declared ctor
    return ⟨.lit (.strVal str), .lit (.strVal str), .const stringName [], some (.strLitRefl str),
      .trans e (.symm e)⟩
  | .strExpand str => do
    let ⟨⟨declared, ctor⟩⟩ ← strSetting known u Γ str
    return ⟨.lit (.strVal str), strLitToConstructor str, .const stringName [],
      some (.strLitExpand str), TypedDefEq.strLitDF rfl declared ctor⟩
  | _ => none

/-! ## Lines of earlier graphs -/

private def allLevelled (u : Nat) : (ts : List Term) → Option (PLift (∀ e ∈ exprs ts, e.LevelWF u))
  | [] => some ⟨by simp⟩
  | t :: ts => do
    let ⟨first⟩ ← t.levelled u
    let ⟨rest⟩ ← allLevelled u ts
    some ⟨by simpa using ⟨first, by simpa using rest⟩⟩

/-- What an earlier line says, if it mentions no universe parameter that the present declaration
lacks. -/
private def said (known : Known h) (g j : Nat) :
    Option ((Δ : List Term) × Shared h u (exprs Δ)) :=
  match hg : known.graphs[g]? with
  | none => none
  | some graph =>
    match hl : graph.lines[j]? with
    | some (some J) =>
      have e := known.holds g graph hg J (Array.mem_of_getElem? hl)
      if more : graph.levels ≤ u then
        some ⟨J.scope, J.left, J.right, J.type, none, e.moreLevels more⟩
      else do
        let ⟨few⟩ ← allLevelled u (J.left :: J.right :: J.type :: J.scope)
        some ⟨J.scope, J.left, J.right, J.type, none, e.fewerLevels few⟩
    | _ => none

/-- What an earlier line says, if it was read at the scope `Γ`. -/
private def cited (known : Known h) (Γ : List Term) (g j : Nat) : Option (Shared h u (exprs Γ)) := do
  let ⟨Δ, e⟩ ← said known g j
  match sameExprs Δ Γ with
  | isTrue same => some (same ▸ e)
  | isFalse _ => none

/-- An earlier family. It is read again: its roles are lines of its graph. Families may rest on others,
`depth` deep. -/
private def citedFamily : (depth g j : Nat) → Read h u (Fam h)
  | 0, _, _ => failure
  | depth + 1, g, j => do
    let known ← getKnown
    let some (g, _, .family kind name roles) := known.graphs.origin (g + 1) g j | failure
    let child (Δ : List Expr) (i : Nat) : Read h u (Entry h u Δ) := do
      let ⟨Γ, same⟩ ← onTable (internAll Δ)
      let some e := cited known Γ g i | failure
      return same ▸ e.entry
    readFamily known child (citedFamily depth g) kind name roles

/-- A step that derives a judgment of the scope `Γ`. -/
private def judgment (Γ : List Term)
    (child : (Δ : List Term) → Nat → Read h u (Shared h u (exprs Δ)))
    (famChild : Nat → Read h u (Fam h)) (op : Step) : Read h u (Shared h u (exprs Γ)) := do
  let known ← getKnown
  match op with
  | .core s => coreStep Γ child s
  | .field i st receiver refs =>
    let st ← child Γ st
    let s ← child Γ receiver
    let steps ← refs.mapM (child Γ)
    let some e := projectField known i st.entry s.entry (steps.map Shared.entry) | failure
    let .proj S _ _ := e.left | failure
    let ⟨left, _⟩ ← onTable (proj S i s.left)
    let ⟨right, _⟩ ← onTable (proj S i s.right)
    share [left, right] e
  | .project p v args =>
    let p ← child Γ p
    let v ← child Γ v
    let steps ← args.mapM (child Γ)
    let some e := projectCtor known p.entry v.entry (steps.map Shared.entry) | failure
    share [p.left, v.left, p.type] e
  | .expand t a =>
    let t ← child Γ t
    let a ← child Γ a
    let some e := expandStruct known t.entry a.entry | failure
    share [t.left, a.left, t.type] e
  | .natOp name args (some f) =>
    let some e := familyStep h u (exprs Γ) name args (← famChild f) | failure
    share [] e
  | .natOp name args none =>
    let some op := natOpOf name | failure
    let [m, n] := args | failure
    let ⟨valid⟩ ← law op
    share [] ⟨NatLitArith.app2 op.name (NatLitArith.litE m) (NatLitArith.litE n), op.eval m n,
      .const op.ty [], some (natOpDeriv op m n),
      LiteralAdmission.reuse valid u .safe ((exprs Γ).map LocalDecl.cdecl) m n⟩
  | .earlier k g j =>
    if fits : k ≤ Γ.length then
      Shared.weaken known Γ k fits (← liftM (cited known (Γ.drop k) g j))
    else failure
  | .family .. => failure
  | lit =>
    let some e := literal known u (exprs Γ) lit | failure
    share [] e

/-- Ordinary nodes are read at a scope; family nodes at none. The derivation of a premise
keeps the premise's address. -/
private def apply : (s : Slot) → ((t : Slot) → Nat → Read h u (Result h u t)) → Step →
    Read h u (Result h u s)
  | .ctx Γ, child, op =>
    (judgment Γ (fun Δ j => premise j (child (.ctx Δ) j)) (child .family) op :
      Read h u (Shared h u (exprs Γ)))
  | .family, child, .family kind name roles => do
    (readFamily (← getKnown) (fun Δ j => do
        let ⟨Γ, same⟩ ← onTable (internAll Δ)
        return same ▸ (← premise j (child (.ctx Γ) j)).entry) (child .family) kind name roles :
      Read h u (Fam h))
  | .family, _, .earlier _ g j => (citedFamily 32 g j : Read h u (Fam h))
  | .family, _, _ => failure
where
  premise {Δ : List Expr} (j : Nat) (read : Read h u (Shared h u Δ)) : Read h u (Shared h u Δ) := do
    let e ← read
    return { e with deriv := e.deriv.map (.step j) }

/-- A step of a graph as it was read: a judgment with its scope, or a family. A receipt is
written from these. -/
inductive ReadStep where
  | judgment (scope : List Expr) (deriv : ProjDeriv)
  | family (cert : FamilyCert)

private def judgmentOf : Option (Σ s : Slot, Result h u s) → Option Judgment
  | some ⟨.ctx Γ, e⟩ => let e : Shared h u (exprs Γ) := e; some ⟨Γ, e.left, e.right, e.type⟩
  | _ => none

private theorem lines_hold (steps : Array Step) (cache : Array (Option (Σ s : Slot, Result h u s))) :
    Graph.Holds h ⟨u, steps, cache.map judgmentOf⟩ := by
  intro J line
  obtain ⟨read, -, said⟩ := Array.mem_map.mp line
  match read with
  | some ⟨.ctx Γ, e⟩ => cases said; exact Shared.valid (Γ := exprs Γ) e
  | some ⟨.family, _⟩ | none => cases said

/-- Read a graph at a scope with the entries `Γ`. If it is kept, later graphs may cite its lines. -/
private def readGraph (kept : Bool) (u : Nat) (Γ : List Expr) (dag : Array Step) :
    StateT (Reading h) Option (Entry h u Γ × Array (Option (Σ s : Slot, Result h u s))) := do
  let ⟨Δ, same⟩ ← modifyGet fun ⟨known, table⟩ =>
    let (scope, table) := internAll Γ table; (scope, ⟨known, table⟩)
  let (d, cache) ← readGraphCache (Result h u) Slot.agrees apply (.ctx Δ) dag
  if kept then
    modify fun ⟨known, table⟩ =>
      ⟨known.read ⟨u, dag, cache.map judgmentOf⟩ (lines_hold dag cache), table⟩
  let d : Shared h u (exprs Δ) := d
  return (same ▸ d.entry, cache)

/-- Read a graph that must derive the judgment `Γ ⊢ a ≡ b : T`. The result proves it. -/
def readProof (u : Nat) (Γ : List Expr) (a b T : Expr) (dag : Array Step) (kept : Bool := true) :
    StateT (Reading h) Option (PLift (Equal h u Γ a b T)) := do
  let (d, _) ← readGraph kept u Γ dag
  let some proof := d.expect a b T | failure
  return proof

theorem readProof_sound {a b T : Expr} {dag : Array Step} {kept : Bool} {reading : Reading h}
    (checked : ((readProof u Γ a b T dag kept).run reading).isSome) :
    TypedDefEq true .strictNeverZero (specEnvOfProjHistory h) (specEqsOfProjHistory h)
      u .safe (Γ.map LocalDecl.cdecl) a b T := by
  obtain ⟨d,_⟩ := Option.isSome_iff_exists.mp checked
  exact d.1.down

/-- The same for a receipt: the steps as they were read, by address. Every step must have a derivation
in the theory of the receipts. -/
def Known.readSteps (known : Known h) (u : Nat) (Γ : List Expr) (a b T : Expr) (dag : Array Step) :
    Option (Array ReadStep) := do
  let ((d, cache), _) ← (readGraph false u Γ dag).run { known := { known with receipt := true } }
  let some _ := d.expect a b T | none
  cache.mapM fun
    | some ⟨.ctx Γ, e⟩ => (e : Shared h u (exprs Γ)).deriv.map (.judgment (exprs Γ))
    | some ⟨.family, f⟩ => some (.family (f : Fam h).cert)
    | none => none

/-! ## The `let` annotations of a declaration -/

/-- One proof for each `let`, read at the scope where it occurs. -/
def readLets {mode : LitMode} (u : Nat) :
    (obs : List (ProjLetObligationM mode)) → List (Array Step) → (kept : Bool := true) →
      StateT (Reading h) Option
      (PLift (∀ ob ∈ obs, Equal h u ob.ctx ob.val ob.val ob.type))
  | [], [], _ => return ⟨fun _ hob => nomatch hob⟩
  | ob :: obs, dag :: dags, kept => do
    let ⟨hd⟩ ← readProof u ob.ctx ob.val ob.val ob.type dag kept
    let ⟨hds⟩ ← readLets u obs dags kept
    return ⟨fun o ho => by
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hd
      · exact hds o ho⟩
  | _, _, _ => failure

/-- A packet proves the claims of the `let`s as closed functions, in any order and number, or has one
graph for each occurrence, in the order of the source. The result has a graph for each occurrence. -/
def readAnnotations {mode : LitMode} (u : Nat) (obs : List (ProjLetObligationM mode))
    (dags : List (Array Step)) : StateT (Reading h) Option
      (PLift (∀ ob ∈ obs, Equal h u ob.ctx ob.val ob.val ob.type) × List (Array Step)) := do
  let { graphs, next := first, .. } := (← get).known
  if dags.all (ClosedLets.isClosed graphs) then
    dags.forM fun dag => discard (readGraph true u [] dag)
    let graphs := (← get).known.graphs
    let functions := (List.range dags.length).flatMap fun i => ClosedLets.functions graphs (first + i)
    let some proofs := obs.mapM fun ob => ClosedLets.proofAt functions ob.ctx ob.val ob.type | failure
    return (← readLets u obs proofs (kept := false), proofs)
  else return (← readLets u obs dags, dags)

/-! ## What a declaration must satisfy -/

/-- The blocks that a declaration installs, by the name of their first type. -/
abbrev Blocks := Lean.Name → Option InductDecl

/-- A block with the value of every `let` put in its place, as in the types and values of the other
declarations. -/
def expanded (b : SpecInductBlock) : SpecInductBlock where
  types := b.types.map fun t => { t with
    type := specZeta t.type
    typeClosed := specZeta_closedN t.typeClosed
    typeLevelWF := specZeta_levelWF t.typeLevelWF }
  ctors := b.ctors.map fun c => { c with
    type := specZeta c.type
    typeClosed := specZeta_closedN c.typeClosed
    typeLevelWF := specZeta_levelWF c.typeLevelWF }
  recs := b.recs.map fun r => { r with
    type := specZeta r.type
    typeClosed := specZeta_closedN r.typeClosed
    typeLevelWF := specZeta_levelWF r.typeLevelWF
    rules := r.rules.map fun q => { q with
      rhs := specZeta q.rhs, rhsClosed := specZeta_closedN q.rhsClosed } }
  typesNonEmpty := by simpa using b.typesNonEmpty

private def withoutLets (b : SpecInductBlock) : Bool :=
  b.types.all (specNoLet ·.type) && b.ctors.all (specNoLet ·.type) &&
    b.recs.all fun r => specNoLet r.type && r.rules.all (specNoLet ·.rhs)

/-- The specification admits the block of a declaration as it is written, so its `let` values have their
annotations, and the records of the export are those that the specification generates. `v` names the
blocks that are installed: the same one, or the one with the value of every `let` put in its place, which
the specification admits as well. -/
def AdmittedAt (limit : Nat) {mode : LitMode} (h : History) (v : Blocks) : ArenaProjDeclM mode → Prop
  | .induct b =>
      let Accepted := SpecInductAdmitted true .strictNeverZero limit (specEnvOfProjHistory h)
        (specEqsOfProjHistory h)
      (∃ written, Accepted b written) ∧
        ∃ block, v b.primaryName = some block ∧ (Accepted b block ∨ Accepted (expanded b) block)
  | .quot q => exportMatchesQuot q = true ∧
      TypedDeclStep true .strictNeverZero arenaAxiomPolicy
        (specEnvOfProjHistory h, specEqsOfProjHistory h)
        ((specEnvOfProjHistory h).addQuot, fun df => specEqsOfProjHistory h df ∨ df = quotEqn)
  | .thm _ | .defn _ | .axm _ => True

/-- An occupied name can rule out at most one candidate for a given
head. The extra probe covers the first unused suffix. The other phases
keep their original allowances. -/
def nameLimit (h : History) : Nat :=
  max checkerFuel ((h.flatMap ProjAdmittedEntry.constInfos).length + 1)

def Admitted {mode : LitMode} (h : History) (v : Blocks) (d : ArenaProjDeclM mode) :=
  AdmittedAt (nameLimit h) h v d

theorem AdmittedAt.more {mode : LitMode} {v : Blocks} {d : ArenaProjDeclM mode}
    {f g : Nat} (le : f ≤ g) (admitted : AdmittedAt f h v d) : AdmittedAt g h v d := by
  cases d with
  | induct b =>
    obtain ⟨⟨written,left⟩,decl,slot,original | expanded⟩ := admitted
    · exact ⟨⟨written,left.more le⟩,decl,slot,.inl (original.more le)⟩
    · exact ⟨⟨written,left.more le⟩,decl,slot,.inr (expanded.more le)⟩
  | _ => exact admitted

theorem Admitted.of_fixed {mode : LitMode} {v : Blocks} {d : ArenaProjDeclM mode}
    (admitted : AdmittedAt checkerFuel h v d) : Admitted h v d :=
  admitted.more (Nat.le_max_left _ _)


/-- A value has the declared type, the type of a theorem is a proposition, and that of an axiom has
a sort. -/
def Typed {mode : LitMode} (h : History) : ArenaProjDeclM mode → Prop
  | .thm t => Equal h t.levelParams.length [] t.type t.type (.sort .zero) ∧
      Equal h t.levelParams.length [] t.value t.value t.type
  | .defn e => Equal h e.levelParams.length [] e.value e.value e.type
  | .axm a => ∃ l, Equal h a.levelParams.length [] a.type a.type (.sort l)
  | .induct _ | .quot _ => True

/-- Every `let` value has its annotation, in the scope of its `let`. -/
def Annotated {mode : LitMode} (h : History) (d : ArenaProjDeclM mode) : Prop :=
  ∀ ob ∈ d.letObligations, Equal h d.levelParams.length ob.ctx ob.val ob.val ob.type

/-- **What a declaration must satisfy in the history before it.** -/
structure Licensed {mode : LitMode} (h : History) (v : Blocks) (d : ArenaProjDeclM mode) : Prop where
  admitted : Admitted h v d
  typed : Typed h d
  annotated : Annotated h d

/-- **A licensed declaration holds as written.** Its terms translate to the zeta-expansions that the
claims are about, with every `let` value typed at its annotation where it stands, used or not. -/
theorem Annotated.asWritten {mode : LitMode} {h : History} {d : ArenaProjDeclM mode}
    (annotated : Annotated h d) :
    let Written (u : Nat) := AsWritten.Tr (specEnvOfProjHistory h) (specEqsOfProjHistory h) u []
    match d with
    | .thm t => Written t.levelParams.length t.rawType.expr t.type ∧
        Written t.levelParams.length t.rawValue.expr t.value
    | .defn e => Written e.levelParams.length e.rawType.expr e.type ∧
        Written e.levelParams.length e.rawValue.expr e.value
    | .axm a => Written a.levelParams.length a.rawType.expr a.type
    | .induct _ | .quot _ => True :=
  match d with
  | .thm t =>
    ⟨AsWritten.tr_of_raw t.rawType fun ob hob => annotated ob (List.mem_append_left _ hob),
      AsWritten.tr_of_raw t.rawValue fun ob hob => annotated ob (List.mem_append_right _ hob)⟩
  | .defn e =>
    ⟨AsWritten.tr_of_raw e.rawType fun ob hob => annotated ob (List.mem_append_left _ hob),
      AsWritten.tr_of_raw e.rawValue fun ob hob => annotated ob (List.mem_append_right _ hob)⟩
  | .axm a => AsWritten.tr_of_raw a.rawType annotated
  | .induct _ | .quot _ => trivial

/-- The block of an inductive or quotient declaration, admitted by the specification's checkers.
Other declarations install none. `blocks` are the earlier ones, in which a nested occurrence finds
its container. With `lets` a block is installed as it is written. A receipt needs that, since its
statements are about the export as it stands. -/
private def admitBlock {mode : LitMode} (probes : Nat) (known : Known h) (blocks : List InductDecl)
    (d : ArenaProjDeclM mode) (lets : Bool := false) :
    Except InductAdmitError { v : Blocks // AdmittedAt (max checkerFuel probes) h v d } :=
  match d with
  | .thm _ | .defn _ | .axm _ => .ok ⟨fun _ => none, trivial⟩
  | .induct b => do
    let ⟨written, accepted⟩ ← accept b
    if lets || withoutLets b then
      return ⟨fun n => if n = b.primaryName then some written else none,
        ⟨written, accepted⟩, written, by simp, .inl accepted⟩
    let ⟨block, installed⟩ ← accept (expanded b)
    return ⟨fun n => if n = b.primaryName then some block else none,
      ⟨written, accepted⟩, block, by simp, .inr installed⟩
  | .quot q =>
    if matching : exportMatchesQuot q = true then
      if quotInfos.any fun ci => (known.env.lookup ci.name).isSome then
        .error (.rejected "quotient constant name already declared")
      else if (known.env.lookup eqName).isNone then
        .error (.declined "Eq not admitted yet before quotient declaration")
      else if !Check.eqInstalledB known.env then
        .error (.rejected "Eq is not the standard inductive type required by quotient declaration")
      else if ok : Check.checkDecl true .strictNeverZero arenaAxiomPolicy known.env
          known.equationList [] checkerFuel .quotDecl = true then
        .ok ⟨fun _ => none, matching, known.env_eq ▸
          Check.checkDecl_sound known.equationList_allowed
            (fun _ _ _ ho => (List.not_mem_nil ho).elim) ok⟩
      else .error (.declined "quotient admission checker refused declaration")
    else .error (.rejected "exported quotient declaration disagrees with canonical Spec.quotInfos")
where
  accept (b : SpecInductBlock) : Except InductAdmitError { block : InductDecl //
      SpecInductAdmitted true .strictNeverZero (max checkerFuel probes) (specEnvOfProjHistory h)
        (specEqsOfProjHistory h) b block } :=
    let budget : Nested.Budget := { Nested.Budget.shared checkerFuel with probes := probes }
    match ok : admitInductWithBudget true .strictNeverZero budget known.env known.equationList
        blocks b with
    | .error e => .error e
    | .ok block => .ok ⟨block.publicDecl, known.env_eq ▸
        (by
          have bound : budget.maximum = max checkerFuel probes := by
            simp only [budget,Nested.Budget.maximum,Nested.Budget.shared]
            omega
          rw [← bound]
          exact admitInductWithBudget_sound known.equationList_allowed ok)⟩

/-- Read the graphs of a declaration's own claims. -/
private def readTyped {mode : LitMode} (ev : Evidence Step) : (d : ArenaProjDeclM mode) →
    StateT (Reading h) Option (PLift (Typed h d))
  | .thm t => do
    let ⟨prop⟩ ← readProof _ [] t.type t.type (.sort .zero) ev.formation
    let ⟨typed⟩ ← readProof _ [] t.value t.value t.type ev.value
    return ⟨prop, typed⟩
  | .defn e => do
    guard ev.formation.isEmpty
    readProof _ [] e.value e.value e.type ev.value
  | .axm a => do
    guard ev.formation.isEmpty
    let some l := ev.axiomLevel? | failure
    let ⟨typed⟩ ← readProof _ [] a.type a.type (.sort l) ev.value
    return ⟨l, typed⟩
  | .induct _ | .quot _ => do
    guard (ev.formation.isEmpty && ev.value.isEmpty)
    return ⟨trivial⟩

/-- Read the evidence for a declaration: that it is typed, and its `let` values too. The evidence is
returned with one graph for each `let`. -/
def license {mode : LitMode} (d : ArenaProjDeclM mode) (ev : Evidence Step) (reading : Reading h) :
    Except String (PLift (Typed h d ∧ Annotated h d) × Evidence Step × Reading h) := do
  let some (⟨typed⟩, reading) := (readTyped ev d).run reading
    | throw s!"{d.name}: {if d matches .induct _ | .quot _ then "unexpected proof in an admission"
        else "proof does not derive the required typed equality"}"
  let some ((⟨annotated⟩, lets), reading) :=
      (readAnnotations d.levelParams.length d.letObligations ev.lets.toList).run reading
    | throw s!"{d.name}: {ev.lets.size} graphs do not prove the annotations of {d.letObligations.length} lets"
  return (⟨typed, annotated⟩, { ev with lets := lets.toArray }, reading)

/-! ## Histories -/

/-- The histories that grow by one licensed declaration at a time. -/
inductive Built : History → Prop where
  | empty : Built []
  | extend {mode : LitMode} {h : History} {v : Blocks} {d : ArenaProjDeclM mode}
      {e : ProjAdmittedEntry} :
      Built h → Licensed h v d → projAdmittedEntryOfDeclWithSpec v d = some e → Built (h ++ [e])

/-- The declarations read so far. -/
structure Prefix where
  entries : History
  constants : Constants entries
  known : Known entries
  /-- The inductive blocks, for the admission of nested ones. -/
  blocks : List InductDecl := []
  built : Built entries
  unique : ((entries.flatMap ProjAdmittedEntry.constInfos).map ConstInfo.name).Nodup

def Prefix.empty : Prefix :=
  ⟨[], .empty, .ofScoped [] (by simp), [], .empty, by simp⟩

/-- The indexed history counts exactly its declared names. No list of
those names is constructed by the executable reader. -/
theorem Prefix.count_names (p : Prefix) :
    p.constants.table.size = (p.entries.flatMap ProjAdmittedEntry.constInfos).length := by
  let ns := ((p.entries.flatMap ProjAdmittedEntry.constInfos).map ConstInfo.name)
  have both : p.constants.table.keys.Perm ns := by
    have mem : ∀ c, c ∈ p.constants.table.keys ↔ c ∈ ns := fun _ =>
      Std.HashMap.mem_keys.trans p.constants.mem_iff
    exact (List.subperm_of_subset Std.HashMap.nodup_keys
      (fun {_} h => (mem _).mp h)).antisymm
        (List.subperm_of_subset p.unique (fun {_} h => (mem _).mpr h))
  simpa only [Std.HashMap.length_keys,ns,List.length_map] using both.length_eq

def Prefix.probes (p : Prefix) : Nat := max checkerFuel (p.constants.table.size + 1)

theorem Prefix.probes_eq (p : Prefix) : p.probes = nameLimit p.entries := by
  rw [probes,nameLimit,p.count_names]

/-- Retain the fixed-width computation with its original soundness
statement, including the exact resource declines. -/
def Prefix.admitFixed {mode : LitMode} (p : Prefix) (d : ArenaProjDeclM mode) (lets : Bool := false) :
    Except InductAdmitError { v : Blocks // AdmittedAt checkerFuel p.entries v d } :=
  (admitBlock checkerFuel p.known p.blocks d lets).map fun v =>
    ⟨v.val, by simpa only [max_self] using v.property⟩

/-- Only nested name generation receives a history-dependent allowance. -/
def Prefix.admit {mode : LitMode} (p : Prefix) (d : ArenaProjDeclM mode) (lets : Bool := false) :
    Except InductAdmitError { v : Blocks // Admitted p.entries v d } :=
  (admitBlock p.probes p.known p.blocks d lets).map fun v =>
    ⟨v.val, by
      have bound : max checkerFuel p.probes = nameLimit p.entries := by
        rw [p.probes_eq,nameLimit]
        omega
      unfold Admitted
      rw [← bound]
      exact v.property⟩

/-- The largest term that enters a history, in nodes as a tree. -/
def maxTermNodes : Nat := 2097152

private def withinSize (e : ProjAdmittedEntry) : Bool :=
  let small (t : Expr) : Bool := (specExprWithinSize maxTermNodes t).isSome
  e.constInfos.all (fun ci => small ci.type && ci.deltaValue?.all small) &&
    e.equations.all fun df => small df.lhs && small df.rhs && small df.type

/-- Extend the history by a licensed declaration. The checks here concern size, scope and names. -/
def Prefix.extend {mode : LitMode} (p : Prefix) (v : Blocks) (d : ArenaProjDeclM mode)
    (licensed : Licensed p.entries v d) : Option (ProjAdmittedEntry × Prefix) := do
  match found : projAdmittedEntryOfDeclWithSpec v d with
  | none => none
  | some e =>
    guard (withinSize e)
    if valid : entryScoped e = true ∧ e.names.Nodup ∧ ∀ c ∈ e.names, c ∉ p.constants.table then
      let constants := p.constants.extend e valid.2
      return (e, {
        entries := p.entries ++ [e]
        constants
        known := (p.known.retain).extend e valid.1 constants
        blocks := match d with
          | .induct b => p.blocks ++ (v b.primaryName).toList
          | _ => p.blocks
        built := .extend p.built licensed found
        unique := by
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.map_append]
          refine List.nodup_append.mpr ⟨p.unique, valid.2.1, ?_⟩
          rintro c hc _ hn rfl
          exact valid.2.2 c hn (p.constants.mem_iff.mpr hc) })
    else none

theorem Prefix.extend_entries {mode : LitMode} {p q : Prefix} {v : Blocks} {d : ArenaProjDeclM mode}
    {licensed : Licensed p.entries v d} {e : ProjAdmittedEntry}
    (step : p.extend v d licensed = some (e, q)) :
    q.entries = p.entries ++ [e] ∧ projAdmittedEntryOfDeclWithSpec v d = some e := by
  unfold extend at step
  split at step
  · cases step
  · next entry he =>
    obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
    split at step
    · cases step; exact ⟨rfl, he⟩
    · cases step

theorem Prefix.persist {mode : LitMode} {p q : Prefix} {v : Blocks} {d : ArenaProjDeclM mode}
    {licensed : Licensed p.entries v d} {e : ProjAdmittedEntry} {u : Nat} {Γ : List Expr}
    {a b T : Expr} (step : p.extend v d licensed = some (e, q))
    (proof : Equal p.entries u Γ a b T) : Equal q.entries u Γ a b T := by
  rw [(extend_entries step).1]
  exact proof.append [e]

theorem Prefix.name_not_reused {mode : LitMode} {p q : Prefix} {v : Blocks} {d : ArenaProjDeclM mode}
    {licensed : Licensed p.entries v d} {e : ProjAdmittedEntry}
    (step : p.extend v d licensed = some (e, q)) (c : Lean.Name) (hc : c ∈ e.names) :
    c ∉ p.constants.table := by
  intro old
  have fresh := q.unique
  rw [(extend_entries step).1, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append] at fresh
  exact (List.nodup_append.mp fresh).2.2 c (p.constants.mem_iff.mp old) c hc rfl

end Mettapedia.Validation.Lean.ProjectionReplay
