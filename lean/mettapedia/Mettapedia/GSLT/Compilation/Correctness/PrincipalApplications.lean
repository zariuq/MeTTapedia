module

public import Mettapedia.GSLT.Compilation.Correctness.DependentFieldGeneration
public import Mettapedia.GSLT.Compilation.Correctness.SharedMovements

/-!
# Principal results of authored operations

The declaration and its actual arguments determine a result before
any expected output type is supplied. The visible telescope checks
the arguments in their source order. The registered declaration then
types the application through its checked field permutation.

A distinct requested type can still be obtained by conversion or
cumulativity. When both types are rigid, an unequal index excludes
every typing proof, independently of any search bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Objects

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.GSLT.LanguageDef.DependentSignatures.ConstructorImage (applyAll interpreted)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Control.FairOccurrenceEnumeration (Enumerates)
open FormationSensitive (DeclarationSpine)
open DependentFormation (regular rigid_equality)

variable {n : Nat} {e : Entry} {L : Language}
  {f : String} {xs : List Pattern} {i : ConstructorNames.Interpretation} {Γ : Context n}

/-- Read the declared result even when a proposed field has no typing
proof. A successful read alone licenses no judgment. -/
def principal (e : Entry) (n : Nat) : Pattern → Option (Term n)
  | .apply op args => do
    let d ← head e op
    let values ← readTelescope e (fun _ => none) d.before.arguments (n := n) Fin.elim0 args
    let σ ← vector d.before.arity values
    return subst σ d.before.result
  | _ => none

theorem principal_iff {a : Term n} :
    principal e n (.apply f xs) = some a ↔
      ∃ (i : ConstructorNames.Interpretation) (σ : Assignment i.before.arity n), head e f = some i ∧
        readTelescope e (fun _ => none) i.before.arguments Fin.elim0 xs = some (forward σ) ∧
        subst σ i.before.result = a := by
  simp only [principal,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,vector_iff]
  constructor
  · rintro ⟨d,h,_,seen,v,rfl,eq⟩
    exact ⟨d,v,h,seen,eq⟩
  · rintro ⟨d,v,h,seen,eq⟩
    exact ⟨d,h,_,seen,v,rfl,eq⟩

variable (formed : DependentJudgments.Formed L)
  (named : head L.entry f = some i)
  {σ : Assignment i.before.arity n}
  (seen : readTelescope L.entry (fun _ => none) i.before.arguments Fin.elim0 xs = some (forward σ))

include named in
private theorem selected : constructor L.entry f = some i := by
  unfold head at named
  split at named <;> first | contradiction | assumption

include named in
private theorem installed : (i.name,i.after) ∈ (program L.entry).profiles := by
  have found := selected named
  have member : i ∈ L.entry.view := by
    unfold constructor at found
    cases first : ConstructorNames.lookup L.entry.view .operation f with
    | none =>
      rw [first] at found
      exact List.mem_of_find?_eq_some
        (show ConstructorNames.lookup L.entry.view .family f = some i from found)
    | some op =>
      rw [first] at found
      obtain rfl := Option.some.inj (show some op = some i from found)
      exact List.mem_of_find?_eq_some first
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp member
  exact L.entry.registered j

include formed named in
theorem spine (valid : Valid L.entry (slots i.before.arguments Γ σ)) :
    DeclarationSpine (rules L.entry) Γ (ConstructorNames.apply i σ) (subst σ i.before.result) := by
  exact ConstructorNames.typed i (declared_head formed.objects (position := none)
    (current := L.entry) rfl (selected named) Γ) ((slots_iff ..).mp valid).2

open DependentFormation (root layout)
open FormationSensitiveRuleSignature (judgment)

include formed named in
/-- In the compiled proof, the site is the registered declaration and
the assignment has exactly its transported order. The first premise
forms that declaration. The remaining premises check the fields. -/
theorem issued_iff (Γ : Context n) (σ : Assignment i.before.arity n) :
    let P := program L.entry
    ∃ (j : P.Index) (τ : Assignment (P.profile j).arity n) (u : Tower.Head)
      (level : P.rules.isUniverse u),
      P.name j = i.name ∧ P.profile j = i.after ∧ forward τ = forward (i.change.move σ) ∧
      root P j Γ τ = .typing (judgment Γ (ConstructorNames.apply i σ) (subst σ i.before.result)) ∧
      (Valid L.entry (slots i.before.arguments Γ σ) ↔
        FormationSensitive.ContextFormation P.rules Γ ∧
        ∃ children, JudgmentCalls.returns (layout P) (root P j Γ τ)
          (.node (root P j Γ τ) ⟨DependentFormation.requirements P j Γ τ u,
            .apply j Γ τ u level⟩ children)) := by
  let P := program L.entry
  obtain ⟨j,pos⟩ := List.mem_iff_get.mp (installed named)
  have op : P.name j = i.name := congrArg Prod.fst pos
  have profile : P.profile j = i.after := congrArg Prod.snd pos
  have actual : ∃ τ : Assignment (P.profile j).arity n,
      forward τ = forward (i.change.move σ) ∧
      (P.profile j).apply (.const (P.name j)) τ = ConstructorNames.apply i σ ∧
      subst τ (P.profile j).result = subst σ i.before.result ∧
      (FormationSensitive.CtxMor P.rules (P.profile j).arguments Γ τ ↔
        FormationSensitive.CtxMor P.rules i.before.arguments Γ σ) := by
    rw [op,profile]
    exact ⟨i.change.move σ,rfl,(interpreted i.name i.change σ).symm,
      i.change.conclusion σ,i.change.typed_iff _ _ _⟩
  obtain ⟨τ,order,subject,result,equiv⟩ := actual
  cases formed.objects _ (List.get_mem P.profiles j) with
  | snoc _ typed univ =>
    refine ⟨j,τ,_,univ,op,profile,order,?_,?_⟩
    · unfold root
      rw [subject,result]
    · rw [DependentFormation.application,slots_iff]
      exact and_congr_right fun _ => ⟨fun h => ⟨typed,equiv.mpr h⟩,fun h => equiv.mp h.2⟩

include named seen in
theorem read_fields (a : Term n) :
    read L.entry Γ (.apply f xs) a =
      some (ConstructorNames.apply i σ, slots i.before.arguments Γ σ) := by
  simp [read,application,named,seen,(vector_iff (forward σ) σ).mpr rfl]

private theorem arguments_apply {k : Nat} (op : DeclName) (τ : Assignment k n)
    (rest : List (Term n)) :
    DependentFormation.arguments (applyAll τ (.const op)) rest = some (op,forward τ ++ rest) := by
  induction k generalizing rest with
  | zero => simp [DependentFormation.arguments,applyAll,forward]
  | succ k ih =>
    rw [applyAll,DependentFormation.arguments,ih]
    simp only [forward,List.ofFn_succ',List.concat_eq_append,Fin.rev_castSucc,Fin.rev_last]
    simp only [List.append_assoc,List.singleton_append]

include named in
/-- The installed signature computes the same result from the elaborated
term, even when the name or field order changed after the occurrence. -/
theorem principal_elaborated (σ : Assignment i.before.arity n) :
    DependentFormation.principal (program L.entry) (ConstructorNames.apply i σ) =
      some (subst σ i.before.result) := by
  have lookup : (program L.entry).profiles.lookup i.name = some i.after := by
    obtain ⟨l,r,eq⟩ := List.append_of_mem (installed named)
    have unique : ((program L.entry).profiles.map Prod.fst).Nodup := L.entry.registration.unique
    rw [eq,List.map_append,List.map_cons] at unique
    exact List.lookup_eq_some_iff.mpr ⟨l,r,eq,fun p mem => bne_iff_ne.mpr
      ((List.nodup_append.mp unique).2.2 _ (List.mem_map_of_mem mem) _ List.mem_cons_self).symm⟩
  have actual : DependentFormation.arguments (ConstructorNames.apply i σ) [] =
      some (i.name, forward (i.change.move σ)) := by
    have same := arguments_apply i.name (i.change.move σ) []
    rw [List.append_nil] at same
    exact same
  have size : (forward (i.change.move σ)).length = i.after.arity := by simp [forward]
  have terms : DependentFormation.assignment _ size = i.change.move σ := by
    have seen := (vector_iff _ (i.change.move σ)).mpr rfl
    rw [vector,dite_eq_left size] at seen
    exact Option.some.inj seen
  have same : i.after.apply (.const i.name) (i.change.move σ) = ConstructorNames.apply i σ :=
    (interpreted i.name i.change σ).symm
  simp only [DependentFormation.principal,actual,bind,Option.bind_some,lookup,dite_eq_left size,
    terms,same,↓reduceIte,i.change.conclusion]
  rfl

include named seen in
/-- At the root the static check detects exactly rigid disagreement.
There is no requirement that the fields have already checked. -/
theorem mismatch_iff (Γ : Context n) (b : Term n) :
    mismatch L.entry Γ (.apply f xs) b 0 = some [] ↔
      DependentFormation.rigid b ∧ DependentFormation.rigid (subst σ i.before.result) ∧
      b ≠ subst σ i.before.result := by
  simp [mismatch,read_fields named seen,conflict,incompatible,DependentFormation.mismatchAt,
    show L.entry.registration.program = program L.entry from rfl,principal_elaborated named,
    and_assoc]

include named seen in
theorem supplied {a : Term n} (yes : Admissible L.entry Γ (.apply f xs) a) :
    Valid L.entry (slots i.before.arguments Γ σ) := by
  obtain ⟨_,v,fields,located,valid,_⟩ := yes
  rw [read_fields named seen] at located
  cases located
  exact valid

include formed named seen in
theorem principal_application :
    Admissible L.entry Γ (.apply f xs) (subst σ i.before.result) ↔
      (Pattern.apply f xs).isGroundAt n ∧ Valid L.entry (slots i.before.arguments Γ σ) := by
  refine ⟨fun h => ⟨h.1,supplied named seen h⟩,?_⟩
  rintro ⟨closed,valid⟩
  have context := ((slots_iff ..).mp valid).1
  have typed := (spine formed named valid).typing
  obtain ⟨_,level,result⟩ := typed.regularity (regular L.entry.registration) context
  exact ⟨closed,_,_,read_fields named seen _,valid,.snoc context result level,context,typed⟩

include formed named seen in
theorem displayed {a : Term n} (yes : Admissible L.entry Γ (.apply f xs) a) :
    TypeAdjustment (rules L.entry) (subst σ i.before.result) a := by
  obtain ⟨_,v,fields,located,valid,_,_,typed⟩ := yes
  rw [read_fields named seen] at located
  cases located
  exact (spine formed named valid).adjustment
    (EmptyRootConversion.piConversionBoundary (rules L.entry) rfl LevelTower.headEq_symmetric) typed

include formed in
theorem recover {p : Pattern} {a b : Term n}
    (result : principal L.entry n p = some a) (yes : Admissible L.entry Γ p b) :
    Admissible L.entry Γ p a ∧ TypeAdjustment (rules L.entry) a b := by
  cases p <;> try contradiction
  obtain ⟨i,σ,named,read,rfl⟩ := principal_iff.mp result
  exact ⟨(principal_application formed named read).mpr ⟨yes.1,supplied named read yes⟩,
    displayed formed named read yes⟩

include formed in
theorem rigid_iff {p : Pattern} {a b : Term n} (result : principal L.entry n p = some a)
    (fixed : DependentFormation.rigid a) (asked : DependentFormation.rigid b) :
    Admissible L.entry Γ p b ↔ Admissible L.entry Γ p a ∧ a = b := by
  constructor
  · intro yes
    obtain ⟨derived,adjustment⟩ := recover formed result yes
    exact ⟨derived,rigid_equality rfl
      (EmptyRootConversion.churchRosser (rules L.entry) rfl LevelTower.headEq_symmetric)
      fixed asked adjustment⟩
  · rintro ⟨yes,rfl⟩
    exact yes

include formed in
theorem principal_shape_iff {p : Pattern} {a : Term n} {u : TypeExpr}
    (result : principal L.entry n p = some a) (shaped : shape L.entry a = some u) :
    Inhabits L.entry Γ p u ↔ Admissible L.entry Γ p a := by
  constructor
  · rintro ⟨_,_,yes⟩
    exact (recover formed result yes).1
  · exact fun yes => ⟨a,shaped,yes⟩

private theorem scoped_args (n : Nat) (f : String) (xs : List Pattern) :
    (Pattern.apply f xs).isGroundAt n = xs.all (Pattern.isGroundAt n) := by
  change Pattern.isGroundListAt n xs = _
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Pattern.isGroundListAt, List.all_cons, ih]

/-- Generate the arguments from their successive domains. Their
substituted result supplies the type of the returned application. -/
def generate (e : Entry) (Γ : Context n) (f : String) (suggest : Term n → List Pattern)
    (fuel rank : Nat) : List (List Pattern × Term n) :=
  match head e f with
  | none => []
  | some i =>
    (Arguments.arguments e Γ i.before.arguments suggest (Pattern.isGroundAt n) fuel rank).map
      fun (xs,σ) => (xs,subst σ i.before.result)

include formed in
theorem generate_exact (Γ : Context n) (f : String) (suggest : Term n → List Pattern) (fuel : Nat) :
    Enumerates (generate L.entry Γ f suggest fuel) (fun z =>
      principal L.entry n (.apply f z.1) = some z.2 ∧ Admissible L.entry Γ (.apply f z.1) z.2) := by
  constructor
  · rintro rank ⟨xs,a⟩ found
    unfold generate at found
    split at found
    · contradiction
    rename_i op named
    obtain ⟨⟨ys,σ⟩,mem,given⟩ := List.mem_map.mp found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj given
    obtain ⟨ground,read,valid⟩ := (Arguments.arguments_exact ..).sound _ _ mem
    rw [← scoped_args n f] at ground
    exact ⟨principal_iff.mpr ⟨op,σ,named,read,rfl⟩,
      (principal_application formed named read).mpr ⟨ground,valid⟩⟩
  · rintro ⟨xs,a⟩ ⟨located,yes⟩
    obtain ⟨d,σ,named,read,eq⟩ := principal_iff.mp located
    have checked := (principal_application formed named read).mp (eq.symm ▸ yes)
    obtain ⟨k,later⟩ :=
      (Arguments.arguments_exact L.entry Γ d.before.arguments suggest (Pattern.isGroundAt n) fuel).complete
        (xs,σ) ⟨(scoped_args n f xs) ▸ checked.1, read, checked.2⟩
    refine ⟨k,fun rank le => ?_⟩
    rw [generate,named]
    exact List.mem_map.mpr ⟨(xs,σ),later rank le,Prod.ext rfl eq⟩

#print axioms principal_application
#print axioms issued_iff
#print axioms mismatch_iff
#print axioms rigid_iff
#print axioms generate_exact

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Objects

namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open DependentJudgments
open ModuleGrammar (Files)

private theorem endpoints {env l sites judge Γ a b s w t}
    (tr : TypedOccurrences.WithTyping.Trace env l sites judge Γ a b s w t) :
    judge Γ s a ∧ judge Γ t b :=
  match tr with
  | .rule _ source _ _ _ _ target => ⟨source,target⟩

variable {files : Files Atom} {r : Reading files} {γ : r.Caller} {a b : Term γ.depth}
  (p : r.ObjectProgram) (q : r.Boundary γ a b) (env : Engine.RelationEnv)
  (domain : Objects.Domain) (v : r.Supply γ)
  {s t : Pattern} {w : Witness} {data : List p.Offer}

theorem executed_inhabits (ran : p.Executed q env domain v s w t data) :
    Objects.Inhabits r.language.entry γ.context s q.input ∧
      Objects.Inhabits r.language.entry γ.context t q.output := by
  obtain ⟨tr,_⟩ := (p.exact_steps ..).mp ran
  obtain ⟨start,stop⟩ := endpoints tr
  have current := Objects.formable_iff r.language.entry γ.context domain q.given
  exact ⟨(current ..).mp start.2,(current ..).mp stop.2⟩

/-- At principal boundaries the internal checks of the machine are
sufficient. In particular neither endpoint needs to be presented
with a separate proposal for its dependent type. -/
theorem principal_endpoints
    (src : Objects.principal r.language.entry γ.depth s = some a)
    (tgt : Objects.principal r.language.entry γ.depth t = some b)
    (ran : p.Executed q env domain v s w t data) :
    Objects.Admissible r.language.entry γ.context s a ∧
      Objects.Admissible r.language.entry γ.context t b := by
  obtain ⟨start,stop⟩ := p.executed_inhabits q env domain v ran
  exact ⟨(Objects.principal_shape_iff v.ready.1 src q.source).mp start,
    (Objects.principal_shape_iff v.ready.1 tgt q.target).mp stop⟩

/-- The proof, resulting term and ordered formation offers survive
unchanged when the application is observed by the dependent machine.
Coverage is eventual in the search rank, with a specific output receipt. -/
theorem principal_moves (h : Objects.Advice)
    (src : Objects.principal r.language.entry γ.depth s = some a)
    (tgt : Objects.principal r.language.entry γ.depth t = some b) :
    p.Executed q env domain v s w t data ↔
      ∃ z : p.Event q env domain v s, z.proof = w ∧ z.target = t ∧ z.data = data ∧
        ∃ k n, ∀ m ≥ n, z ∈ p.moves q env domain v h z.input
          (fun cs => (Listing.receipts cs).atRank k) m := by
  constructor
  · intro ran
    obtain ⟨left,right⟩ := p.principal_endpoints q env domain v src tgt ran
    obtain ⟨x⟩ := (Objects.formed_iff ..).mpr left
    obtain ⟨y⟩ := (Objects.formed_iff ..).mpr right
    let z : p.Event q env domain v s := ⟨x,w,t,y,data,ran⟩
    exact ⟨z,rfl,rfl,rfl,Event.seen p q env domain v h z⟩
  · rintro ⟨z,rfl,rfl,rfl,_⟩
    exact z.checked

/-- The grammar alone can forget the result index. A rigid disagreement
excludes the event even when both result types have the same shape. -/
theorem Event.output_index {b' : Term γ.depth} (z : p.Event q env domain v s)
    (tgt : Objects.principal r.language.entry γ.depth z.target = some b')
    (fixed : DependentFormation.rigid b') (asked : DependentFormation.rigid b) : b' = b :=
  ((Objects.rigid_iff v.ready.1 tgt fixed asked).mp
    ((Objects.formed_iff ..).mp ⟨z.output⟩)).2

#print axioms principal_moves
#print axioms Event.output_index

end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram
