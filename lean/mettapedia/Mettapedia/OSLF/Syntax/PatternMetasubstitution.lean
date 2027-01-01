module

public import Mettapedia.OSLF.Syntax.PatternAsBindingSignature
public import Mettapedia.OSLF.Syntax.ContextualMetavariableAssignment
public import Mettapedia.OSLF.Syntax.Strengthening
public import Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution

/-!
# The scope-correct applier is metavariable instantiation

A rule's right side is a schema of second-order abstract syntax over the pattern signature (`decode`): a
metavariable captured under `c` binders has arity `c`, and each of its occurrences receives its capture
binders, in order, as its arguments (`captureArgs`): the outermost binders of the capture are the outermost
binders of the use. An explicit substitution denotes the substitution it writes (`inst`), binding in its body
only. A collection rest bound to a closed collection of the collection's kind is one metavariable per element,
spliced after the explicit elements.

The executable scope-correct applier `Match.applyBindingsScoped` is the erasure of metavariable instantiation
in an ambient context (`ContextualAssignment.instantiate`) of the decoded right side, with the ambient
variables transported by weakening under the right side's binders
(`applyBindingsScoped_eq_erase_instantiate`, at a rule's root `applyBindingsScoped_root`, and for the rule-aware
applier `applyBindingsForRule_root`). Each operation
of the applier is an instance of a law proved once per signature:
- the lift of a captured value across the binders above its use is weakening, the presheaf action
  (`erase_rename_shiftBy`);
- the substitution of a metavariable's arguments is the monoid multiplication, at a substitution that renames
  (`erase_bind_shiftBy`);
- the evaluation of an explicit substitution is plugging (`erase_bind_extend`);
- lowering a value out of binders it does not use is strengthening (`liftBVars_erase_strengthenT`).
-/

@[expose] public section

namespace Mettapedia.OSLF.Binding.PatternMetasubstitution

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.OSLF.Binding.PatternPresentation

set_option autoImplicit false

/-! ## Substitutions that rename by a shift -/

/-- A substitution **shifts at cutoff `c` by `k`** when every variable is sent to a variable, the indices at or
above `c` moved up by `k`. -/
def ShiftSubAt {Γ Δ : Ctx patSig} (sigma : Sub patSig Γ Δ) (c k : Nat) : Prop :=
  ∀ (s : PatSrt) (v : Var Γ s), erase (sigma s v) = liftBVars c k (.bvar (varIndex v))

theorem liftBVars_bvar (c k n : Nat) :
    liftBVars c k (.bvar n) = if c ≤ n then .bvar (n + k) else .bvar n := by
  simp only [liftBVars, ge_iff_le]

theorem shiftSubAt_liftSub {Γ Δ : Ctx patSig} {sigma : Sub patSig Γ Δ} {c k : Nat}
    (shifts : ShiftSubAt sigma c k) : ∀ (bs : List PatSrt), ShiftSubAt (liftSub sigma bs) (c + bs.length) k
  | [] => fun s v => by
      rw [List.length_nil, Nat.add_zero]
      exact shifts s v
  | _ :: bs => by
      intro s v
      cases v with
      | zero =>
          show Pattern.bvar 0 = _
          rw [liftBVars_bvar, if_neg (by simp [varIndex])]
          rfl
      | succ w =>
          have inner := shiftSubAt_liftSub shifts bs s w
          show erase (weaken (liftSub sigma bs s w)) = _
          rw [weaken, erase_rename_shift (fun _ x => Var.succ x) 0 shiftsAt_succ, inner]
          simp only [varIndex, List.length_cons, liftBVars_bvar]
          by_cases h : c + bs.length ≤ varIndex w
          · rw [if_pos h, if_pos (by omega)]
            simp only [liftBVars_bvar, if_pos (Nat.zero_le _)]
            congr 1
            omega
          · rw [if_neg h, if_neg (by omega)]
            simp only [liftBVars_bvar, if_pos (Nat.zero_le _)]

mutual
/-- **Erasure turns a substitution that shifts into index shifting.** -/
theorem erase_bind_shiftBy : ∀ {Γ Δ : Ctx patSig} (sigma : Sub patSig Γ Δ) (c k : Nat)
    (_ : ShiftSubAt sigma c k) {s : PatSrt} (t : Term patSig Γ s),
    erase (bind sigma t) = liftBVars c k (erase t)
  | _, _, sigma, c, k, h, _, .var v => by
      show erase (sigma _ v) = liftBVars c k (Pattern.bvar (varIndex v))
      exact h _ v
  | _, _, _, _, _, _, _, .op (.fvarOp _) _ => by simp only [bind, erase, liftBVars]
  | _, _, sigma, c, k, h, _, .op (.applyOp lbl arity) args => by
      show Pattern.apply lbl (eraseArgs (bindArgs sigma args)) = _
      rw [eraseArgs_bind_shiftBy sigma c k h args (fun e he => by rw [List.eq_of_mem_replicate he])]
      simp only [erase, liftBVars, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList_eq_map]
  | _, _, sigma, c, k, h, _, .op (.lamOp nm) (.cons body .nil) => by
      show Pattern.lambda nm (erase (bind (liftSub sigma [PatSrt.pat]) body)) = _
      rw [erase_bind_shiftBy (liftSub sigma [PatSrt.pat]) (c + 1) k
        (by simpa using shiftSubAt_liftSub h [PatSrt.pat]) body]
      simp only [erase, liftBVars]
  | _, _, sigma, c, k, h, _, .op (.multiLamOp ar nms) (.cons body .nil) => by
      show Pattern.multiLambda ar nms (erase (bind (liftSub sigma (List.replicate ar PatSrt.pat)) body)) = _
      rw [erase_bind_shiftBy (liftSub sigma (List.replicate ar PatSrt.pat)) (c + ar) k
        (by simpa using shiftSubAt_liftSub h (List.replicate ar PatSrt.pat)) body]
      simp only [erase, liftBVars]
  | _, _, sigma, c, k, h, _, .op .substOp (.cons body (.cons repl .nil)) => by
      show Pattern.subst (erase (bind (liftSub sigma [PatSrt.pat]) body))
        (erase (bind (liftSub sigma []) repl)) = _
      rw [erase_bind_shiftBy (liftSub sigma [PatSrt.pat]) (c + 1) k
          (by simpa using shiftSubAt_liftSub h [PatSrt.pat]) body,
        erase_bind_shiftBy (liftSub sigma []) c k (by exact h) repl]
      simp only [erase, liftBVars]
  | _, _, sigma, c, k, h, _, .op (.collOp knd arity rst) args => by
      show Pattern.collection knd (eraseArgs (bindArgs sigma args)) rst = _
      rw [eraseArgs_bind_shiftBy sigma c k h args (fun e he => by rw [List.eq_of_mem_replicate he])]
      simp only [erase, liftBVars, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList_eq_map]

theorem eraseArgs_bind_shiftBy : ∀ {Γ Δ : Ctx patSig} (sigma : Sub patSig Γ Δ) (c k : Nat)
    (_ : ShiftSubAt sigma c k) {as : List (List PatSrt × PatSrt)} (args : Args patSig as Γ),
    (∀ e ∈ as, e.1 = []) → eraseArgs (bindArgs sigma args) = (eraseArgs args).map (liftBVars c k)
  | _, _, _, _, _, _, _, .nil, _ => rfl
  | _, _, sigma, c, k, h, (bs, _) :: rest, .cons hd tl, hnb => by
      have hbs : bs = [] := hnb _ List.mem_cons_self
      have hlift : ShiftSubAt (liftSub sigma bs) c k := by
        subst hbs
        exact h
      show erase (bind (liftSub sigma bs) hd) :: eraseArgs (bindArgs sigma tl) = _
      rw [erase_bind_shiftBy (liftSub sigma bs) c k hlift hd,
        eraseArgs_bind_shiftBy sigma c k h tl (fun e he => hnb e (List.mem_cons_of_mem _ he))]
      simp only [eraseArgs, List.map_cons]
end

/-! ## Variables at indices -/

/-- The variable of a scope at a de Bruijn index. -/
def varAt : (Ξ : Ctx patSig) → (index : Nat) → index < Ξ.length → Var Ξ PatSrt.pat
  | [], _, inside => absurd inside (Nat.not_lt_zero _)
  | PatSrt.pat :: _, 0, _ => .zero
  | _ :: rest, index + 1, inside => .succ (varAt rest index (Nat.lt_of_succ_lt_succ inside))

theorem varIndex_varAt : ∀ (Ξ : Ctx patSig) (index : Nat) (inside : index < Ξ.length),
    varIndex (varAt Ξ index inside) = index
  | [], _, inside => absurd inside (Nat.not_lt_zero _)
  | PatSrt.pat :: _, 0, _ => rfl
  | PatSrt.pat :: rest, index + 1, inside => by
      show varIndex (varAt rest index _) + 1 = index + 1
      rw [varIndex_varAt rest index]

theorem varIndex_weakenVar {Δ : Ctx patSig} {c : PatSrt} :
    ∀ (bs : List PatSrt) (v : Var Δ c), varIndex (weakenVar bs v) = bs.length + varIndex v
  | [], v => by simp [weakenVar]
  | _ :: bs, v => by
      simp only [weakenVar, varIndex, varIndex_weakenVar bs v, List.length_cons]
      omega

/-! ## Schemas over the pattern signature -/

section Schemas

variable {M : List (MetaArity patSig)}

/-- A schema term at the one sort. -/
def schemaAtPat {Ξ : Ctx patSig} : {s : PatSrt} → Term (withMetas patSig M) Ξ s →
    Term (withMetas patSig M) Ξ PatSrt.pat
  | PatSrt.pat, t => t

/-- A term at the one sort. -/
def termAtPat {Δ : Ctx patSig} : {s : PatSrt} → Term patSig Δ s → Term patSig Δ PatSrt.pat
  | PatSrt.pat, t => t

theorem erase_termAtPat {Δ : Ctx patSig} : ∀ {s : PatSrt} (t : Term patSig Δ s), erase (termAtPat t) = erase t
  | PatSrt.pat, _ => rfl

/-- The use's binder that a capture binder of a metavariable names, as an argument. -/
def spineVar (Ξ : Ctx patSig) : (b : PatSrt) → (index : Nat) → index < Ξ.length →
    Term (withMetas patSig M) ([] ++ Ξ) b
  | PatSrt.pat, index, inside => .var (varAt Ξ index inside)

/-- **The capture spine.** At an occurrence under the binders `Ξ`, a metavariable whose arity has `n` sorts
receives, for its `j`-th capture binder (innermost first), the use's binder `Ξ.length - n + j`. -/
def captureArgs (Ξ : Ctx patSig) : (arity : List PatSrt) → arity.length ≤ Ξ.length →
    Args (withMetas patSig M) (arity.map fun b => ([], b)) Ξ
  | [], _ => .nil
  | b :: rest, fits =>
      .cons (spineVar Ξ b (Ξ.length - (rest.length + 1)) (by simp at fits; omega))
        (captureArgs Ξ rest (by simp at fits; omega))

/-- An occurrence of a metavariable under the binders `Ξ`, applied to its capture spine. -/
def occurrence (Ξ : Ctx patSig) (m : Fin M.length) (fits : (M.get m).1.length ≤ Ξ.length) :
    Term (withMetas patSig M) Ξ PatSrt.pat :=
  schemaAtPat (Term.op (S := withMetas patSig M) (Sum.inr (MetaOp.mk m)) (captureArgs Ξ (M.get m).1 fits))

/-- An occurrence, when the metavariable's capture fits under the binders `Ξ`. -/
def occurrence? (Ξ : Ctx patSig) (m : Fin M.length) : Option (Term (withMetas patSig M) Ξ PatSrt.pat) :=
  if fits : (M.get m).1.length ≤ Ξ.length then some (occurrence Ξ m fits) else none

/-- A list of terms of one sort as the arguments of a variadic operator. -/
def argsOfList {T : Signature} {Γ : Ctx T} {s : T.Srt} :
    (terms : List (Term T Γ s)) → Args T (List.replicate terms.length ([], s)) Γ
  | [] => .nil
  | t :: rest => .cons t (argsOfList rest)

theorem eraseArgs_argsOfList {Γ : Ctx patSig} :
    ∀ (terms : List (Term patSig Γ PatSrt.pat)), eraseArgs (argsOfList terms) = terms.map erase
  | [] => rfl
  | t :: rest => by
      show erase t :: eraseArgs (argsOfList rest) = _
      rw [eraseArgs_argsOfList rest]
      rfl

mutual
/-- **The schema a pattern denotes** under the binders `Ξ`, for the metavariables `metaOf` names and the rests
`restOf` resolves. A bound index is a variable of `Ξ`; a metavariable is an occurrence applied to its capture
spine, a name only `restOf` resolves is the collection of its members' occurrences, and any other name is an
atom; an explicit substitution is the substitution it writes; a rest resolved to elements of the collection's
kind contributes one occurrence per element, and any other rest stays a rest. A metavariable whose capture has
more binders than the occurrence has no schema. -/
def decode (metaOf : String → Option (Fin M.length))
    (restOf : String → Option (CollType × List (Fin M.length))) :
    (Ξ : Ctx patSig) → Pattern → Option (Term (withMetas patSig M) Ξ PatSrt.pat)
  | Ξ, .bvar index => if inside : index < Ξ.length then some (.var (varAt Ξ index inside)) else none
  | Ξ, .fvar name =>
      match metaOf name with
      | some m => occurrence? Ξ m
      | none =>
          match restOf name with
          | some (kind, members) => (members.mapM (occurrence? Ξ)).map fun spliced =>
              Term.op (S := withMetas patSig M) (Sum.inl (PatOp.collOp kind spliced.length none))
                (argsOfList spliced)
          | none => some (Term.op (S := withMetas patSig M) (Sum.inl (PatOp.fvarOp name)) .nil)
  | Ξ, .apply label arguments => (decodeList metaOf restOf Ξ arguments).map fun terms =>
      Term.op (S := withMetas patSig M) (Sum.inl (PatOp.applyOp label terms.length)) (argsOfList terms)
  | Ξ, .lambda name body => (decode metaOf restOf (PatSrt.pat :: Ξ) body).map fun b =>
      Term.op (S := withMetas patSig M) (Sum.inl (PatOp.lamOp name)) (.cons b .nil)
  | Ξ, .multiLambda arity names body =>
      (decode metaOf restOf (List.replicate arity PatSrt.pat ++ Ξ) body).map fun b =>
        Term.op (S := withMetas patSig M) (Sum.inl (PatOp.multiLamOp arity names)) (.cons b .nil)
  | Ξ, .subst body replacement =>
      (decode metaOf restOf (PatSrt.pat :: Ξ) body).bind fun b =>
        (decode metaOf restOf Ξ replacement).map fun r => inst b r
  | Ξ, .collection kind elements rest =>
      (decodeList metaOf restOf Ξ elements).bind fun terms =>
        match rest with
        | none =>
            some (Term.op (S := withMetas patSig M) (Sum.inl (PatOp.collOp kind terms.length none))
              (argsOfList terms))
        | some name =>
            match restOf name with
            | some (bound, members) =>
                if bound = kind then
                  (members.mapM (occurrence? Ξ)).map fun spliced =>
                    Term.op (S := withMetas patSig M)
                      (Sum.inl (PatOp.collOp kind (terms ++ spliced).length none)) (argsOfList (terms ++ spliced))
                else
                  some (Term.op (S := withMetas patSig M) (Sum.inl (PatOp.collOp kind terms.length (some name)))
                    (argsOfList terms))
            | none =>
                some (Term.op (S := withMetas patSig M) (Sum.inl (PatOp.collOp kind terms.length (some name)))
                  (argsOfList terms))

/-- The schemas of a list of patterns. -/
def decodeList (metaOf : String → Option (Fin M.length))
    (restOf : String → Option (CollType × List (Fin M.length))) :
    (Ξ : Ctx patSig) → List Pattern → Option (List (Term (withMetas patSig M) Ξ PatSrt.pat))
  | _, [] => some []
  | Ξ, pattern :: patterns =>
      (decode metaOf restOf Ξ pattern).bind fun t =>
        (decodeList metaOf restOf Ξ patterns).map fun ts => t :: ts
end

end Schemas

/-! ## Instantiation, read off by erasure -/

section Instantiation

variable {M : List (MetaArity patSig)}

/-- An ambient substitution **transported under `depth` binders**: the ambient index `k` is the use's index
`depth + k`. -/
def AmbientAt {Γ Δ : Ctx patSig} (ambient : Sub patSig Γ Δ) (depth : Nat) : Prop :=
  ∀ (s : PatSrt) (v : Var Γ s), erase (ambient s v) = .bvar (depth + varIndex v)

/-- A substitution of the schema's own variables that **fixes their indices**. -/
def FixesIndices {Ξ Δ : Ctx patSig} (valuation : Sub patSig Ξ Δ) : Prop :=
  ∀ (s : PatSrt) (v : Var Ξ s), erase (valuation s v) = .bvar (varIndex v)

theorem shiftsAtBy_weakenVar {Γ : Ctx patSig} (bs : List PatSrt) :
    ShiftsAtBy (fun (_ : PatSrt) (v : Var Γ _) => weakenVar bs v) 0 bs.length := by
  intro s v
  rw [varIndex_weakenVar, if_pos (Nat.zero_le _), Nat.add_comm]

theorem ambientAt_weakenSub {Γ Δ : Ctx patSig} {ambient : Sub patSig Γ Δ} {depth : Nat}
    (transported : AmbientAt ambient depth) (bs : List PatSrt) :
    AmbientAt (ContextualAssignment.weakenSub bs ambient) (depth + bs.length) := by
  intro s v
  show erase (rename (fun _ w => weakenVar bs w) (ambient s v)) = _
  rw [erase_rename_shiftBy _ 0 bs.length (shiftsAtBy_weakenVar bs), transported, liftBVars_bvar,
    if_pos (Nat.zero_le _)]
  congr 1
  omega

theorem fixesIndices_liftSub {Ξ Δ : Ctx patSig} {valuation : Sub patSig Ξ Δ}
    (fixes : FixesIndices valuation) : ∀ (bs : List PatSrt), FixesIndices (liftSub valuation bs)
  | [] => fun s v => fixes s v
  | _ :: bs => by
      intro s v
      cases v with
      | zero => rfl
      | succ w =>
          show erase (weaken (liftSub valuation bs s w)) = _
          rw [weaken, erase_rename_shift (fun _ x => Var.succ x) 0 shiftsAt_succ, fixesIndices_liftSub fixes bs s w,
            liftBVars_bvar, if_pos (Nat.zero_le _)]
          rfl

theorem instantiate_schemaAtPat {Γ Ξ Δ : Ctx patSig} (body : ContextualAssignment patSig M Γ)
    (ambient : Sub patSig Γ Δ) (valuation : Sub patSig Ξ Δ) :
    ∀ {s : PatSrt} (t : Term (withMetas patSig M) Ξ s),
      ContextualAssignment.instantiate body ambient valuation (schemaAtPat t) =
        termAtPat (ContextualAssignment.instantiate body ambient valuation t)
  | PatSrt.pat, _ => rfl

/-- The capture spine, instantiated: the argument for capture binder `j` is the use's index
`Ξ.length - n + j`. -/
theorem erase_instantiate_captureArgs {Γ Ξ Δ : Ctx patSig} (body : ContextualAssignment patSig M Γ)
    (ambient : Sub patSig Γ Δ) {valuation : Sub patSig Ξ Δ} (fixes : FixesIndices valuation) :
    ∀ (arity : List PatSrt) (fits : arity.length ≤ Ξ.length) (s : PatSrt) (w : Var arity s),
      erase (ContextualAssignment.instantiate body ambient valuation (argsToSub (captureArgs Ξ arity fits) s w)) =
        .bvar (Ξ.length - arity.length + varIndex w)
  | [], _, _, w => nomatch w
  | PatSrt.pat :: rest, fits, _, .zero => by
      show erase (valuation _ (varAt Ξ (Ξ.length - (rest.length + 1)) _)) = _
      rw [fixes, varIndex_varAt]
      rfl
  | PatSrt.pat :: rest, fits, s, .succ w => by
      show erase (ContextualAssignment.instantiate body ambient valuation
        (argsToSub (captureArgs Ξ rest _) s w)) = _
      rw [erase_instantiate_captureArgs body ambient fixes rest _ s w]
      simp only [List.length_cons, varIndex] at fits ⊢
      congr 1
      omega

theorem erase_joinSub_shift {Γ Δ : Ctx patSig} : ∀ (dependencies : Ctx patSig) (k : Nat)
    (arguments : Sub patSig dependencies Δ) (ambient : Sub patSig Γ Δ),
    (∀ s w, erase (arguments s w) = .bvar (varIndex w + k)) →
    (∀ s w, erase (ambient s w) = .bvar (dependencies.length + varIndex w + k)) →
      ShiftSubAt (ContextualAssignment.joinSub arguments ambient) 0 k
  | [], k, _, ambient, _, ambientShift => by
      intro s v
      show erase (ambient s v) = _
      rw [ambientShift, liftBVars_bvar, if_pos (Nat.zero_le _)]
      simp
  | _ :: dependencies, k, arguments, ambient, argumentShift, ambientShift => by
      intro s v
      cases v with
      | zero =>
          show erase (arguments _ .zero) = _
          rw [argumentShift, liftBVars_bvar, if_pos (Nat.zero_le _)]
          rfl
      | succ w =>
          have inner := erase_joinSub_shift dependencies (k + 1) (fun s v => arguments s (.succ v)) ambient
            (fun s w => by rw [argumentShift]; simp only [varIndex]; congr 1; omega)
            (fun s w => by rw [ambientShift]; simp only [List.length_cons]; congr 1; omega) s w
          show erase (ContextualAssignment.joinSub (fun s v => arguments s (.succ v)) ambient s w) = _
          rw [inner, liftBVars_bvar, liftBVars_bvar, if_pos (Nat.zero_le _), if_pos (Nat.zero_le _)]
          simp only [varIndex]
          congr 1
          omega

/-- **An occurrence instantiates to its value lifted** from the metavariable's capture to the binders of the
use: the capture spine and the transported ambient context together rename by the difference. -/
theorem erase_instantiate_occurrence {Γ Ξ Δ : Ctx patSig} (body : ContextualAssignment patSig M Γ)
    {ambient : Sub patSig Γ Δ} {valuation : Sub patSig Ξ Δ} (transported : AmbientAt ambient Ξ.length)
    (fixes : FixesIndices valuation) (m : Fin M.length) (fits : (M.get m).1.length ≤ Ξ.length) :
    erase (ContextualAssignment.instantiate body ambient valuation (occurrence Ξ m fits)) =
      liftBVars 0 (Ξ.length - (M.get m).1.length) (erase (body m)) := by
  rw [occurrence, instantiate_schemaAtPat, erase_termAtPat]
  show erase (ContextualAssignment.apply body m
    (argsToSub (ContextualAssignment.instantiateArgs body ambient valuation (captureArgs Ξ (M.get m).1 fits)))
    ambient) = _
  refine erase_bind_shiftBy _ 0 _ (erase_joinSub_shift _ _ _ _ (fun s w => ?_) (fun s w => ?_)) (body m)
  · rw [ContextualAssignment.argsToSub_instantiateArgs body ambient valuation (M.get m).1,
      erase_instantiate_captureArgs body ambient fixes (M.get m).1 fits s w]
    congr 1
    omega
  · rw [transported]
    congr 1
    omega

theorem erase_instantiate_spliced {Γ Ξ Δ : Ctx patSig} (body : ContextualAssignment patSig M Γ)
    {ambient : Sub patSig Γ Δ} {valuation : Sub patSig Ξ Δ} (transported : AmbientAt ambient Ξ.length)
    (fixes : FixesIndices valuation) {depth : Nat} :
    ∀ (members : List (Fin M.length)) {spliced : List (Term (withMetas patSig M) Ξ PatSrt.pat)},
      (∀ m ∈ members, (M.get m).1.length = depth) → members.mapM (occurrence? Ξ) = some spliced →
        spliced.map (fun t => erase (ContextualAssignment.instantiate body ambient valuation t)) =
          (members.map fun m => erase (body m)).map (liftBVars 0 (Ξ.length - depth))
  | [], _, _, found => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at found
      subst found
      rfl
  | m :: members, spliced, arities, found => by
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at found
      obtain ⟨t, here, ts, rest, rfl⟩ := found
      simp only [occurrence?] at here
      split at here
      · rename_i fits
        cases here
        simp only [List.map_cons]
        rw [erase_instantiate_occurrence body transported fixes m fits,
          arities m List.mem_cons_self,
          erase_instantiate_spliced body transported fixes members
            (fun other inside => arities other (List.mem_cons_of_mem _ inside)) rest]
      · cases here

theorem eraseArgs_instantiateArgs_argsOfList {Γ Ξ Δ : Ctx patSig} (body : ContextualAssignment patSig M Γ)
    (ambient : Sub patSig Γ Δ) (valuation : Sub patSig Ξ Δ) :
    ∀ (terms : List (Term (withMetas patSig M) Ξ PatSrt.pat)),
      eraseArgs (ContextualAssignment.instantiateArgs body ambient valuation (argsOfList terms)) =
        terms.map fun t => erase (ContextualAssignment.instantiate body ambient valuation t)
  | [] => rfl
  | t :: rest => by
      show erase (ContextualAssignment.instantiate body (ContextualAssignment.weakenSub [] ambient)
          (liftSub valuation []) t) ::
        eraseArgs (ContextualAssignment.instantiateArgs body ambient valuation (argsOfList rest)) = _
      have lifted : liftSub valuation [] = valuation := by
        funext s v
        rfl
      rw [ContextualAssignment.weakenSub_nil, lifted, eraseArgs_instantiateArgs_argsOfList body ambient valuation rest]
      rfl

theorem liftBVars_collection (c k : Nat) (kind : CollType) (elements : List Pattern) (rest : Option String) :
    liftBVars c k (.collection kind elements rest) = .collection kind (elements.map (liftBVars c k)) rest := by
  simp only [liftBVars, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList_eq_map]

/-- **Bindings that assign the decoded metavariables**, at the binding sites `sites`. A name `metaOf` names is
bound to the erasure of its value and captured in `sites` under as many binders as its arity has sorts; a rest
`restOf` resolves is bound to the closed collection of its members' values, all captured where the rest is; a
rest it does not resolve is bound to no closed collection; and a name neither resolves is unbound. -/
structure Represents (sites : Pattern) (bindings : Bindings) {Γ : Ctx patSig}
    (body : ContextualAssignment patSig M Γ) (metaOf : String → Option (Fin M.length))
    (restOf : String → Option (CollType × List (Fin M.length))) : Prop where
  value : ∀ name m, metaOf name = some m → bindings.lookup name = some (erase (body m))
  captured : ∀ name m, metaOf name = some m → captureDepth name 0 sites = some (M.get m).1.length
  restValue : ∀ name kind members, restOf name = some (kind, members) →
    bindings.lookup name = some (.collection kind (members.map fun m => erase (body m)) none)
  restCaptured : ∀ name kind members, restOf name = some (kind, members) →
    ∃ depth, captureDepth name 0 sites = some depth ∧ ∀ m ∈ members, (M.get m).1.length = depth
  restOpen : ∀ name, restOf name = none → ∀ kind elements,
    bindings.lookup name ≠ some (.collection kind elements none)
  unbound : ∀ name, metaOf name = none → restOf name = none → bindings.lookup name = none

theorem find?_of_lookup {bindings : Bindings} {name : String} {value : Pattern}
    (found : bindings.lookup name = some value) :
    ∃ key, bindings.find? (fun entry => entry.1 == name) = some (key, value) := by
  simp only [Bindings.lookup, Option.map_eq_some_iff] at found
  obtain ⟨⟨key, other⟩, entry, rfl⟩ := found
  exact ⟨key, entry⟩

theorem find?_eq_none_of_lookup {bindings : Bindings} {name : String}
    (missing : bindings.lookup name = none) : bindings.find? (fun entry => entry.1 == name) = none := by
  simpa only [Bindings.lookup, Option.map_eq_none_iff] using missing

theorem lookup_of_find? {bindings : Bindings} {name key : String} {value : Pattern}
    (found : bindings.find? (fun entry => entry.1 == name) = some (key, value)) :
    bindings.lookup name = some value := by
  simp only [Bindings.lookup, found, Option.map_some]

mutual
/-- **The scope-correct applier is the erasure of metavariable instantiation.** Under the binders `Ξ` of the
right side, with the ambient context transported by weakening across them and the schema's own variables
fixed, applying bindings that assign the decoded metavariables computes the erasure of instantiating the
decoded schema. -/
theorem applyBindingsScoped_eq_erase_instantiate {sites : Pattern} {bindings : Bindings} {Γ : Ctx patSig}
    {body : ContextualAssignment patSig M Γ} {metaOf : String → Option (Fin M.length)}
    {restOf : String → Option (CollType × List (Fin M.length))}
    (represents : Represents sites bindings body metaOf restOf) :
    ∀ (rhs : Pattern) {Ξ Δ : Ctx patSig} {ambient : Sub patSig Γ Δ} {valuation : Sub patSig Ξ Δ}
      {t : Term (withMetas patSig M) Ξ PatSrt.pat},
      AmbientAt ambient Ξ.length → FixesIndices valuation → decode metaOf restOf Ξ rhs = some t →
        applyBindingsScoped sites bindings Ξ.length rhs =
          erase (ContextualAssignment.instantiate body ambient valuation t)
  | .bvar index, Ξ, _, _, valuation, t, _, fixes, decoded => by
      simp only [decode] at decoded
      split at decoded
      · rename_i inside
        cases decoded
        show Pattern.bvar index = erase (valuation _ (varAt Ξ index inside))
        rw [fixes, varIndex_varAt]
      · cases decoded
  | .fvar name, Ξ, _, ambient, valuation, t, transported, fixes, decoded => by
      simp only [decode] at decoded
      split at decoded
      · rename_i m named
        simp only [occurrence?] at decoded
        split at decoded
        · rename_i fits
          cases decoded
          obtain ⟨key, found⟩ := find?_of_lookup (represents.value name m named)
          simp only [applyBindingsScoped, found, represents.captured name m named]
          exact (erase_instantiate_occurrence body transported fixes m fits).symm
        · cases decoded
      · rename_i unnamed
        split at decoded
        · rename_i kind members resolved
          simp only [Option.map_eq_some_iff] at decoded
          obtain ⟨spliced, found, rfl⟩ := decoded
          obtain ⟨key, bound⟩ := find?_of_lookup (represents.restValue name kind members resolved)
          obtain ⟨depth, captured, arities⟩ := represents.restCaptured name kind members resolved
          simp only [applyBindingsScoped, bound, captured, liftBVars_collection]
          show _ = Pattern.collection kind (eraseArgs (ContextualAssignment.instantiateArgs body ambient valuation
            (argsOfList spliced))) none
          rw [eraseArgs_instantiateArgs_argsOfList, erase_instantiate_spliced body transported fixes members arities found]
        · rename_i unresolved
          cases decoded
          simp only [applyBindingsScoped,
            find?_eq_none_of_lookup (represents.unbound name unnamed unresolved)]
          rfl
  | .apply label arguments, Ξ, _, ambient, valuation, t, transported, fixes, decoded => by
      simp only [decode, Option.map_eq_some_iff] at decoded
      obtain ⟨terms, found, rfl⟩ := decoded
      rw [applyBindingsScoped_apply,
        applyBindingsScopedList_eq_erase_instantiate represents arguments transported fixes found]
      show _ = Pattern.apply label (eraseArgs (ContextualAssignment.instantiateArgs body ambient valuation
        (argsOfList terms)))
      rw [eraseArgs_instantiateArgs_argsOfList]
  | .lambda name inner, Ξ, _, ambient, valuation, t, transported, fixes, decoded => by
      simp only [decode, Option.map_eq_some_iff] at decoded
      obtain ⟨b, found, rfl⟩ := decoded
      have recurse := applyBindingsScoped_eq_erase_instantiate represents inner
        (ambient := ContextualAssignment.weakenSub [PatSrt.pat] ambient)
        (valuation := liftSub valuation [PatSrt.pat])
        (by simpa using ambientAt_weakenSub transported [PatSrt.pat]) (fixesIndices_liftSub fixes _) found
      simp only [applyBindingsScoped]
      rw [show Ξ.length + 1 = (PatSrt.pat :: Ξ).length from rfl, recurse]
      rfl
  | .multiLambda arity names inner, Ξ, _, ambient, valuation, t, transported, fixes, decoded => by
      simp only [decode, Option.map_eq_some_iff] at decoded
      obtain ⟨b, found, rfl⟩ := decoded
      have recurse := applyBindingsScoped_eq_erase_instantiate represents inner
        (ambient := ContextualAssignment.weakenSub (List.replicate arity PatSrt.pat) ambient)
        (valuation := liftSub valuation (List.replicate arity PatSrt.pat))
        (by simpa [Nat.add_comm] using ambientAt_weakenSub transported (List.replicate arity PatSrt.pat))
        (fixesIndices_liftSub fixes _) found
      simp only [applyBindingsScoped]
      rw [show Ξ.length + arity = (List.replicate arity PatSrt.pat ++ Ξ).length by simp [Nat.add_comm], recurse]
      rfl
  | .subst inner replacement, Ξ, _, ambient, valuation, t, transported, fixes, decoded => by
      simp only [decode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at decoded
      obtain ⟨b, bodyFound, r, replacementFound, rfl⟩ := decoded
      have bodyRecurse := applyBindingsScoped_eq_erase_instantiate represents inner
        (ambient := ContextualAssignment.weakenSub [PatSrt.pat] ambient)
        (valuation := liftSub valuation [PatSrt.pat])
        (by simpa using ambientAt_weakenSub transported [PatSrt.pat]) (fixesIndices_liftSub fixes _) bodyFound
      have replacementRecurse := applyBindingsScoped_eq_erase_instantiate represents replacement
        transported fixes replacementFound
      simp only [applyBindingsScoped]
      rw [show Ξ.length + 1 = (PatSrt.pat :: Ξ).length from rfl, bodyRecurse, replacementRecurse,
        ContextualAssignment.instantiate_inst, inst, erase_bind_extend]
  | .collection kind elements rest, Ξ, _, ambient, valuation, t, transported, fixes, decoded => by
      simp only [decode, Option.bind_eq_some_iff] at decoded
      obtain ⟨terms, found, decoded⟩ := decoded
      have explicit := applyBindingsScopedList_eq_erase_instantiate represents elements transported fixes found
      simp only [applyBindingsScoped, applyBindingsScopedList_eq_map] at explicit ⊢
      cases rest with
      | none =>
          cases decoded
          show _ = Pattern.collection kind (eraseArgs (ContextualAssignment.instantiateArgs body ambient valuation
            (argsOfList terms))) none
          rw [eraseArgs_instantiateArgs_argsOfList, ← explicit]
          simp [restSplice]
      | some name =>
          simp only at decoded
          split at decoded
          · rename_i bound members resolved
            obtain ⟨key, boundFound⟩ := find?_of_lookup (represents.restValue name bound members resolved)
            split at decoded
            · rename_i sameKind
              subst sameKind
              simp only [Option.map_eq_some_iff] at decoded
              obtain ⟨spliced, splicedFound, rfl⟩ := decoded
              obtain ⟨depth, captured, arities⟩ := represents.restCaptured name bound members resolved
              show _ = Pattern.collection bound (eraseArgs (ContextualAssignment.instantiateArgs body ambient valuation
                (argsOfList (terms ++ spliced)))) none
              rw [eraseArgs_instantiateArgs_argsOfList, List.map_append, ← explicit,
                erase_instantiate_spliced body transported fixes members arities splicedFound]
              simp [restSplice, boundFound, captured]
            · rename_i otherKind
              cases decoded
              show _ = Pattern.collection kind (eraseArgs (ContextualAssignment.instantiateArgs body ambient valuation
                (argsOfList terms))) (some name)
              rw [eraseArgs_instantiateArgs_argsOfList, ← explicit]
              simp [restSplice, boundFound, otherKind]
          · rename_i unresolved
            cases decoded
            show _ = Pattern.collection kind (eraseArgs (ContextualAssignment.instantiateArgs body ambient valuation
              (argsOfList terms))) (some name)
            rw [eraseArgs_instantiateArgs_argsOfList, ← explicit]
            have notSpliced := represents.restOpen name unresolved
            cases boundFound : bindings.find? (fun entry => entry.1 == name) with
            | none => simp [restSplice, boundFound]
            | some entry =>
                obtain ⟨key, value⟩ := entry
                have looked := lookup_of_find? boundFound
                cases value with
                | collection boundKind boundElements boundRest =>
                    cases boundRest with
                    | none => exact absurd looked (notSpliced boundKind boundElements)
                    | some _ => simp [restSplice, boundFound]
                | _ => simp [restSplice, boundFound]

/-- The list companion. -/
theorem applyBindingsScopedList_eq_erase_instantiate {sites : Pattern} {bindings : Bindings} {Γ : Ctx patSig}
    {body : ContextualAssignment patSig M Γ} {metaOf : String → Option (Fin M.length)}
    {restOf : String → Option (CollType × List (Fin M.length))}
    (represents : Represents sites bindings body metaOf restOf) :
    ∀ (patterns : List Pattern) {Ξ Δ : Ctx patSig} {ambient : Sub patSig Γ Δ} {valuation : Sub patSig Ξ Δ}
      {terms : List (Term (withMetas patSig M) Ξ PatSrt.pat)},
      AmbientAt ambient Ξ.length → FixesIndices valuation → decodeList metaOf restOf Ξ patterns = some terms →
        patterns.map (applyBindingsScoped sites bindings Ξ.length) =
          terms.map fun t => erase (ContextualAssignment.instantiate body ambient valuation t)
  | [], _, _, _, _, terms, _, _, decoded => by
      simp only [decodeList, Option.some.injEq] at decoded
      subst decoded
      rfl
  | pattern :: patterns, _, _, _, _, terms, transported, fixes, decoded => by
      simp only [decodeList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at decoded
      obtain ⟨t, here, ts, rest, rfl⟩ := decoded
      simp only [List.map_cons]
      rw [applyBindingsScoped_eq_erase_instantiate represents pattern transported fixes here,
        applyBindingsScopedList_eq_erase_instantiate represents patterns transported fixes rest]
end

/-- **At a rule's root**: the right side, decoded under no binders, instantiated in the ambient context of the
values with no further substitution, erases to what the scope-correct applier computes. -/
theorem applyBindingsScoped_root {sites : Pattern} {bindings : Bindings} {Γ : Ctx patSig}
    {body : ContextualAssignment patSig M Γ} {metaOf : String → Option (Fin M.length)}
    {restOf : String → Option (CollType × List (Fin M.length))}
    (represents : Represents sites bindings body metaOf restOf) {rhs : Pattern}
    {t : Term (withMetas patSig M) [] PatSrt.pat} (decoded : decode metaOf restOf [] rhs = some t) :
    applyBindingsScoped sites bindings 0 rhs =
      erase (ContextualAssignment.instantiate body (fun _ v => Term.var v)
        (fun _ (v : Var ([] : Ctx patSig) _) => nomatch v) t) :=
  applyBindingsScoped_eq_erase_instantiate represents rhs (fun _ v => by simp [erase])
    (fun _ (v : Var ([] : Ctx patSig) _) => nomatch v) decoded

/-- **A rule's reduct is the erased instance of its right side**: the rule-aware applier of the reference and the
sorted step, which reads capture depths from the rule's left side, applied to bindings that assign the decoded
metavariables at that left side. -/
theorem applyBindingsForRule_root (language : LanguageDef.Source) {rule : RewriteRule} {bindings : Bindings}
    {Γ : Ctx patSig} {body : ContextualAssignment patSig M Γ} {metaOf : String → Option (Fin M.length)}
    {restOf : String → Option (CollType × List (Fin M.length))}
    (represents : Represents rule.left bindings body metaOf restOf)
    {t : Term (withMetas patSig M) [] PatSrt.pat} (decoded : decode metaOf restOf [] rule.right = some t) :
    Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule language rule bindings =
      erase (ContextualAssignment.instantiate body (fun _ v => Term.var v)
        (fun _ (v : Var ([] : Ctx patSig) _) => nomatch v) t) := by
  rw [Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule_eq_syntactic, applyRuleBindings]
  exact applyBindingsScoped_root represents decoded

end Instantiation

/-! ## Lowering is strengthening -/

/-- **A strengthened value lifts back to the value it came from**: lowering a value out of binders it does not
use is strengthening along the weakening, read through erasure. -/
theorem liftBVars_erase_strengthenT {Γ Δ : Ctx patSig} {rho : Ren patSig Γ Δ} {c k : Nat}
    (shifts : ShiftsAtBy rho c k) (St : Strengthener rho) {s : PatSrt} {t : Term patSig Δ s}
    {t' : Term patSig Γ s} (strengthened : strengthenT St t = some t') :
    liftBVars c k (erase t') = erase t := by
  rw [← rename_strengthenT St t t' strengthened, erase_rename_shiftBy rho c k shifts]

end Mettapedia.OSLF.Binding.PatternMetasubstitution
