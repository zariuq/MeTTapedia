module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopedDictionary

/-!
# Lexical frames for inference calls

The lookup primitive uses only the input key and pairs of terms. A
rule may also see the telescope and the families of the hypotheses.
The family vector has one entry for each hypothesis, in bank order.
Its length separates the local rows from the supplied facts. The
original question can be recovered without re-encoding any term.

A final port can hold syntactic views of the frame, for example the
arguments for a premise under a known binder. Its value plays no
role in recovering the question or in the two lookup equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Frame

open Hosting.Premises
open ModedInferences
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst matchAtom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program Equation matchValue)
open CompletedEquations PeTTaExecution
open Eval (Control)

variable {K : Type} {F : Inferences K} (p : Page F)
  (encode : Term K → Atom) (views : Question K → Atom)

def tags (hs : List (Hypothesis (Term K))) : List Atom :=
  hs.map fun h => .grounded (.int (Int.ofNat h.family))

def extra (q : Question K) : List Atom :=
  [.expression (q.context.map encode),.expression (tags q.hypotheses),views q]

def arguments (q : Question K) :=
  Dictionary.arguments encode (p.inputs q) ++ extra encode views q

def layout := Dictionary.layoutWith encode p.inputs (extra encode views)

private theorem local_rows (inj : Function.Injective encode)
    (xs ys : List (Hypothesis (Term K))) (as bs : List (Term K × Term K))
    (families : tags xs = tags ys)
    (rows : Dictionary.bank encode (xs.map (fun h => (h.input,h.output)) ++ as) =
      Dictionary.bank encode (ys.map (fun h => (h.input,h.output)) ++ bs)) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [tags]
  | cons x xs ih =>
    cases ys with
    | nil => simp [tags] at families
    | cons y ys =>
      obtain ⟨⟨a,b⟩,i⟩ := x
      obtain ⟨⟨c,d⟩,j⟩ := y
      simp only [tags,List.map_cons,List.cons.injEq,Atom.grounded.injEq] at families
      have eq : i = j := by simpa using families.1
      simp only [Dictionary.bank,List.map_cons,List.cons_append,
        Atom.expression.injEq,List.cons.injEq] at rows
      have ab : a = c ∧ b = d := by
        simpa [Dictionary.entry,inj.eq_iff] using rows.1
      rw [eq,ab.1,ab.2,ih ys families.2 (congrArg Atom.expression rows.2)]

theorem faithful (inj : Function.Injective encode) :
    Function.Injective (arguments p encode views) := by
  rintro ⟨s,h,x⟩ ⟨t,k,y⟩ eq
  simp only [arguments,Dictionary.arguments,Page.inputs,extra,
    List.cons_append,List.nil_append,List.cons.injEq,Atom.expression.injEq] at eq
  obtain ⟨e,rows,ctx,fam,_⟩ := eq
  have scope : s = t := List.map_injective_iff.mpr inj ctx
  have hypotheses : h = k := local_rows encode inj h k _ _ fam rows
  rw [scope,hypotheses,inj e]

/-- Every equation has the same five input ports. Its body can use
the pattern bindings just like any other PeTTa equation. -/
structure Arm where
  key : Atom
  rows : Atom := .var "rows"
  telescope : Atom := .var "telescope"
  families : Atom := .var "families"
  views : Atom := .var "views"
  body : Atom

def equation (a : Arm) : Equation :=
  ⟨"infer-row",[a.key,a.rows,a.telescope,a.families,a.views],a.body⟩

def enter : Equation := equation { key := .var "key", body := Dictionary.delegate.body }

def host (rules : List Arm) : Program where
  equations := [Dictionary.front,Dictionary.tail,enter] ++ rules.map equation
  declarations := []

theorem size (rules : List Arm) : (host rules).equations.length = 3 + rules.length := by
  simp [host]
  omega

variable (rules : List Arm)

theorem arity (i : Dictionary.Request (Term K) ⊕ Question K) :
    OrdinaryCall (host rules) ((layout p encode views).head i) ((layout p encode views).inputs i) := by
  cases i <;> exact ⟨rfl,rfl,rfl,List.mem_cons_self⟩

theorem private_rows (r : Dictionary.Request (Term K)) :
    (layout p encode views).rows (host rules) (.inl r) =
      (Dictionary.layout encode p.inputs).rows (Dictionary.host []) (.inl r) := by
  change (([Dictionary.front,Dictionary.tail,enter] ++ rules.map equation).filterMap
    (selected "lookup-row" (Dictionary.arguments encode r))) =
    [Dictionary.front,Dictionary.tail,Dictionary.delegate].filterMap
      (selected "lookup-row" (Dictionary.arguments encode r))
  have rest : (rules.map equation).filterMap
      (selected "lookup-row" (Dictionary.arguments encode r)) = [] := by
    simp [List.filterMap_map,equation,selected]
  rw [List.filterMap_append,rest,List.append_nil]
  rfl

def env (q : Question K) : Subst :=
  [("views",views q),("families",.expression (tags q.hypotheses)),
    ("telescope",.expression (q.context.map encode)),
    ("rows",Dictionary.bank encode (p.inputs q).rows),("key",encode q.input)]

def chosen (q : Question K) : List Control :=
  (rules.map equation).filterMap (selected "infer-row" (arguments p encode views q))

theorem main_rows (q : Question K) :
    (layout p encode views).rows (host rules) (.inr q) =
      .evaluate (env p encode views q) Dictionary.delegate.body ::
        chosen p encode views rules q := by
  change (([Dictionary.front,Dictionary.tail,enter] ++ rules.map equation).filterMap
    (selected "infer-row" (arguments p encode views q))) = _
  rw [List.filterMap_append]
  simp [chosen,Dictionary.front,Dictionary.tail,enter,equation,selected,arguments,
    env,Dictionary.arguments,Page.inputs,extra,matchValue.matchValues,Dictionary.var_match,
    Subst.lookup,List.find?]

variable [DecidableEq K] [∀ s, DecidableEq (F.Names s)]

def ImplementsRules (g : Tests F) : Prop :=
  ∀ q, Selection (layout p encode views) (host rules)
    ((p.ruleCode g q).subst (fun i => .call (.inr i)))
    (chosen p encode views rules q)

theorem implements (g : Tests F) (inj : Function.Injective encode)
    (shape : ImplementsRules p encode views rules g) :
    Implements (layout p encode views) (host rules) (p.executable g) :=
  Dictionary.install encode p.inputs inj (p.ruleCode g) (extra encode views) (host rules)
    (arity p encode views rules) (private_rows p encode views rules)
    (fun q => ⟨_,_,main_rows p encode views rules q,rfl,rfl,shape q⟩)

theorem realized_iff (g : Tests F) (inj : Function.Injective encode)
    (shape : ImplementsRules p encode views rules g)
    (q : Question K) (w z : World) (b : Multiset (Term K)) :
    ReturnsBag (layout p encode views) (host rules) (.inr q) w b z ↔
      p.clauses.Ends .written q b ∧ w = z :=
  p.executed_iff g (implements p encode views rules g inj shape) inj q w z b

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Frame
