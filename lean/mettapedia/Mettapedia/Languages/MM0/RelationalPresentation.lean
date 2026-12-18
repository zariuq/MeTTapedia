module

public import Mettapedia.Languages.MM0.GSLTPresentability

/-!
# Relational inference schemata over a parameter domain

An atom has a predicate and its ordered arguments. A rule has a finite
list of variables, a list of premise atoms and a conclusion. Variables may
be omitted, identified, repeated or permuted. The same rule is interpreted
over arbitrary parameters. In a GSLT those parameters can be open terms
of a binding signature. A relational schema only passes them along.

MM0 receives one term declaration per predicate and one axiom per schema.
There is no enumeration of ground instances. Reflection interprets every
target instance, even at arguments outside the image of the public
encoding, by mapping those arguments back into the parameter domain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.RelationalPresentation

open Mettapedia.GSLT (InferenceTheory)
open Mettapedia.OSLF.Binding (Signature Ctx Term Args MetaArity)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment signature generator
  instantiate instantiateArgs instantiate_generator)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps (DerivFrom)
open Kernel GSLTPresentation GSLTCompilation GSLTPresentability GSLTQuotient

variable {H A B C : Type} {ar : H → Nat} {n : Nat}

structure Atom (ar : H → Nat) (A : Type) where
  head : H
  args : Fin (ar head) → A

def Atom.map (f : A → B) (a : Atom ar A) : Atom ar B :=
  ⟨a.head, f ∘ a.args⟩

theorem Atom.map_comp (f : A → B) (g : B → C) (a : Atom ar A) :
    (a.map f).map g = a.map (g ∘ f) := rfl

theorem Atom.map_injective {f : A → B} (hf : Function.Injective f) :
    Function.Injective (Atom.map (ar := ar) f) := by
  rintro ⟨h,a⟩ ⟨k,b⟩ eq
  have hk : h = k := congrArg Atom.head eq
  subst k
  have same : f ∘ a = f ∘ b := eq_of_heq (Atom.mk.inj eq).2
  exact congrArg (Atom.mk h) (funext fun i => hf (congrFun same i))

structure Clause (ar : H → Nat) where
  vars : Nat
  premises : List (Atom ar (Fin vars))
  conclusion : Atom ar (Fin vars)

variable (rules : Fin n → Clause ar)

abbrev theory (A : Type) : InferenceTheory where
  Judgment := Atom ar A
  rule y ps := ∃ (i : Fin n) (σ : Fin (rules i).vars → A),
    (rules i).conclusion.map σ = y ∧ (rules i).premises.map (Atom.map σ) = ps

section GSLT

variable {S : Signature} (s : S.Srt) (Γ : Ctx S)

/-- The underlying GSLT. The parameters of each rule range over terms
in the fixed object context, with the caller's full ambient frame. -/
def arity (S : Signature) (s : S.Srt) (ar : H → Nat) (h : H) : List (MetaArity S) :=
  List.replicate (ar h) ([],s)

abbrev Object (S : Signature) (s : S.Srt) (Γ : Ctx S) (F : Frame S) :=
  Term (signature S F.arity) Γ s

def argumentsOf {F : Frame S} : (k : Nat) → (Fin k → Object S s Γ F) →
    Args (signature S F.arity) (List.replicate k ([],s)) Γ
  | 0, _ => .nil
  | k+1, values => .cons (values 0) (argumentsOf k (fun i => values i.succ))

def judgment {F : Frame S} (a : Atom ar (Object S s Γ F)) :
    Judgment (arity S s ar) F :=
  ⟨a.head,Γ,argumentsOf s Γ (ar a.head) a.args⟩

theorem arguments_injective {F : Frame S} (k : Nat) :
    Function.Injective (argumentsOf s Γ (F := F) k) := by
  induction k with
  | zero => intro a b _; exact Subsingleton.elim _ _
  | succ k ih =>
    intro a b h
    rw [argumentsOf, argumentsOf] at h
    obtain ⟨first,rest⟩ := Args.cons.inj h
    have same := ih rest
    exact funext fun i => Fin.cases first (fun j => congrFun same j) i

theorem judgment_injective {F : Frame S} :
    Function.Injective (judgment (ar := ar) s Γ (F := F)) := by
  rintro ⟨h,a⟩ ⟨k,b⟩ eq
  have hk : h = k := congrArg Judgment.head eq
  subst k
  have same := eq_of_heq (Judgment.mk.inj eq).2.2
  exact congrArg (Atom.mk h) (arguments_injective s Γ _ same)

abbrev parameters (k : Nat) : Frame S := ⟨Fin k, fun _ => (Γ,s)⟩

def pattern {k : Nat} (a : Atom ar (Fin k)) :
    Judgment (arity S s ar) (parameters s Γ k) :=
  judgment s Γ (a.map (generator (S := S) (parameters s Γ k).arity))

def presentation : Presentation (arity S s ar) where
  Site := Fin n
  rule i := ⟨parameters s Γ (rules i).vars, (rules i).premises.map (pattern s Γ),
    pattern s Γ (rules i).conclusion⟩

theorem instantiate_pattern {F : Frame S} {k : Nat} (σ : Fin k → Object S s Γ F)
    (a : Atom ar (Fin k)) :
    (pattern s Γ a).instantiate σ = judgment s Γ (a.map σ) := by
  have aux (m : Nat) (xs : Fin m → Fin k) :
      instantiateArgs (S := S) (source := (parameters s Γ k).arity) (target := F.arity) σ
        (argumentsOf s Γ (F := parameters s Γ k) m (generator (parameters s Γ k).arity ∘ xs)) =
        argumentsOf s Γ (F := F) m (σ ∘ xs) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [argumentsOf, argumentsOf, instantiateArgs]
      simp only [Function.comp_apply, instantiate_generator]
      exact congrArg (Args.cons (bs := []) (σ (xs 0))) (ih fun i => xs i.succ)
  exact congrArg (Judgment.mk a.head Γ) (aux _ a.args)

/-- Instantiating the actual GSLT program gives exactly the image of
the source rule instances, with no restriction on the ambient frame. -/
theorem instances_eq (F : Frame S) :
    instances (presentation rules s Γ) F =
      (theory rules (Object S s Γ F)).pushforward (judgment s Γ) := by
  unfold instances InferenceTheory.pushforward
  congr 1
  funext x ps
  apply propext
  constructor
  · rintro ⟨i,σ,rfl,rfl⟩
    refine ⟨_,_,⟨i,σ,rfl,rfl⟩, ?_, ?_⟩
    · exact (instantiate_pattern s Γ (F := F) σ (rules i).conclusion).symm
    · change _ = List.map (fun p => Judgment.instantiate σ p)
        ((rules i).premises.map (pattern s Γ))
      erw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ => (instantiate_pattern s Γ (F := F) σ p).symm
  · rintro ⟨y,qs,⟨i,σ,rfl,rfl⟩,rfl,rfl⟩
    refine ⟨i,σ,instantiate_pattern s Γ (F := F) σ (rules i).conclusion,?_⟩
    change List.map (fun p => Judgment.instantiate σ p)
      ((rules i).premises.map (pattern s Γ)) = _
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun p _ => instantiate_pattern s Γ (F := F) σ p

theorem open_instances_iff {F : Frame S}
    (xs : List (Atom ar (Object S s Γ F))) (j : Atom ar (Object S s Γ F)) :
    (instances (presentation rules s Γ) F).Derives
      (· ∈ xs.map (judgment s Γ)) (judgment s Γ j) ↔
      (theory rules (Object S s Γ F)).Derives (· ∈ xs) j := by
  let G := presentation rules s Γ
  let R := theory rules (Object S s Γ F)
  let f := judgment s Γ (F := F) (ar := ar)
  have changeRules : (instances G F).rule = (R.pushforward f).rule := by
    exact (InferenceTheory.mk.inj (instances_eq rules s Γ F)).2 |> eq_of_heq
  have same := congrArg (fun r : Judgment (arity S s ar) F → List (Judgment (arity S s ar) F) → Prop =>
    (InferenceTheory.mk _ r).Derives (· ∈ xs.map f) (f j)) changeRules
  refine (iff_of_eq same).trans ?_
  have h := R.pushforward_iff_of_injective f (judgment_injective s Γ) (· ∈ xs) j
  have image : (fun y => ∃ a, a ∈ xs ∧ f a = y) = (fun y => y ∈ xs.map f) :=
    funext fun _ => propext List.mem_map.symm
  rw [image] at h
  exact h

theorem holds_iff {F : Frame S} (j : Atom ar (Object S s Γ F)) :
    (presentation rules s Γ).Holds (judgment s Γ j) ↔
      (theory rules (Object S s Γ F)).Holds j := by
  rw [← instances_iff]
  simpa [InferenceTheory.Holds] using open_instances_iff rules s Γ [] j

section Recognition

variable {k : Nat}

/-- Read the metavariable heads in argument order. The scope of each
application is checked against the full generator below. -/
def keys? : (m : Nat) →
    Args (signature S (parameters s Γ k).arity) (List.replicate m ([],s)) Γ →
    Option (Fin m → Fin k)
  | 0, .nil => some Fin.elim0
  | m+1, .cons (.op (.inr op) _) rest => do
    let tail ← keys? m rest
    return Fin.cases op.key tail
  | _+1, .cons _ _ => none

private theorem keys?_generators (m : Nat) (xs : Fin m → Fin k) :
    keys? s Γ (k := k) m (argumentsOf s Γ (F := parameters s Γ k) m
      (generator (parameters s Γ k).arity ∘ xs)) = some xs := by
  induction m with
  | zero => exact congrArg some (Subsingleton.elim _ _)
  | succ m ih =>
    change (keys? s Γ (k := k) m (argumentsOf s Γ (F := parameters s Γ k) m
        (generator (parameters s Γ k).arity ∘ (fun i => xs i.succ)))).bind
      (fun ys => some (Fin.cases (xs 0) ys)) = some xs
    rw [ih (fun i => xs i.succ)]
    exact congrArg some (funext fun i => Fin.cases rfl (fun _ => rfl) i)

variable [DecidableEq S.Srt] [∀ t, DecidableEq (S.Op t)]

/-- Recognize a relational schema in a contextual judgment. A metavariable
applied to a permutation or a proper substitution cannot pass this test. -/
def readPattern? (j : Judgment (arity S s ar) (parameters s Γ k)) : Option (Atom ar (Fin k)) :=
  letI : ∀ t, DecidableEq ((signature S (parameters s Γ k).arity).Op t) :=
    fun t => inferInstanceAs (DecidableEq (S.Op t ⊕ Mettapedia.OSLF.Binding.ContextualFamily.Operator
      (parameters s Γ k).arity t))
  if h : j.context = Γ then do
    let args : Args (signature S (parameters s Γ k).arity) (arity S s ar j.head) Γ :=
      cast (congrArg (Args (signature S (parameters s Γ k).arity) (arity S s ar j.head)) h)
        j.arguments
    let xs ← keys? s Γ (k := k) (ar j.head) args
    let expected : Args (signature S (parameters s Γ k).arity) (arity S s ar j.head) Γ :=
      argumentsOf s Γ (F := parameters s Γ k) (ar j.head)
        (generator (parameters s Γ k).arity ∘ xs)
    if args = expected then return ⟨j.head,xs⟩ else none
  else none

theorem readPattern?_iff (j : Judgment (arity S s ar) (parameters s Γ k))
    (p : Atom ar (Fin k)) :
    readPattern? s Γ j = some p ↔ j = pattern s Γ p := by
  constructor
  · rcases j with ⟨h,ctx,args⟩
    intro read
    unfold readPattern? at read
    split at read
    · rename_i eq
      change ctx = Γ at eq
      subst ctx
      obtain ⟨xs,_,hit⟩ := Option.bind_eq_some_iff.mp read
      dsimp only at hit
      split at hit
      · rename_i same
        obtain rfl := Option.some.inj hit
        exact congrArg (Judgment.mk h Γ) same
      · contradiction
    · contradiction
  · rintro rfl
    rcases p with ⟨h,xs⟩
    unfold readPattern?
    split
    · refine Option.bind_eq_some_iff.mpr ⟨xs,keys?_generators s Γ (ar h) xs,?_⟩
      dsimp only
      split
      · rfl
      · rename_i ne
        exact (ne rfl).elim
    · rename_i ne
      exact (ne rfl).elim

/-- Read one inference in a numbered contextual frame. -/
def readClause? (ps : List (Judgment (arity S s ar) (parameters s Γ k)))
    (j : Judgment (arity S s ar) (parameters s Γ k)) : Option (Clause ar) := do
  return ⟨k, ← ps.mapM (readPattern? s Γ), ← readPattern? s Γ j⟩

theorem readClause?_eq (ps : List (Atom ar (Fin k))) (x : Atom ar (Fin k)) :
    readClause? s Γ (ps.map (pattern s Γ)) (pattern s Γ x) = some ⟨k,ps,x⟩ := by
  have paired : (ps.map (pattern s Γ)).mapM (readPattern? s Γ) = some ps := by
    apply List.mapM_eq_some_iff_forall₂.mpr
    induction ps with
    | nil => exact .nil
    | cons h t ih => exact .cons ((readPattern?_iff ..).mpr rfl) ih
  simp [readClause?, paired, (readPattern?_iff s Γ _ x).mpr rfl]

theorem readClause?_sound (ps : List (Judgment (arity S s ar) (parameters s Γ k)))
    (j : Judgment (arity S s ar) (parameters s Γ k)) {r : Clause ar}
    (ok : readClause? s Γ ps j = some r) :
    ∃ qs x, r = ⟨k,qs,x⟩ ∧ ps = qs.map (pattern s Γ) ∧ j = pattern s Γ x := by
  obtain ⟨qs,pair,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨x,hit,done⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨qs,x,(Option.some.inj done).symm,?_,(readPattern?_iff ..).mp hit⟩
  have paired := List.mapM_eq_some_iff_forall₂.mp pair
  clear ok rest pair done
  induction paired with
  | nil => rfl
  | cons eq _ ih => exact congrArg₂ List.cons ((readPattern?_iff ..).mp eq) ih

open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)

def readRule? (r : ContextualInference (arity S s ar))
    (frame : r.frame = parameters s Γ k) : Option (Clause ar) :=
  readClause? s Γ (frame ▸ r.premises) (frame ▸ r.conclusion)

theorem readRule?_sound (r : ContextualInference (arity S s ar))
    (frame : r.frame = parameters s Γ k) {c : Clause ar}
    (ok : readRule? s Γ r frame = some c) :
    r = ⟨parameters s Γ c.vars,c.premises.map (pattern s Γ),pattern s Γ c.conclusion⟩ := by
  rcases r with ⟨F,ps,j⟩
  change F = parameters s Γ k at frame
  subst F
  obtain ⟨qs,x,rfl,rfl,rfl⟩ := readClause?_sound s Γ ps j ok
  rfl

/-- Recognize all the sites of a finite presentation. The numbering
and frame sizes supply only the arities. Bodies come from the GSLT. -/
def readRules? (G : Presentation (arity S s ar)) (sites : Fin n ≃ G.Site)
    (sizes : Fin n → Nat) (frames : ∀ i, (G.rule (sites i)).frame = parameters s Γ (sizes i)) :
    Option (Fin n → Clause ar) :=
  let entries := Array.ofFn fun i => readRule? s Γ (G.rule (sites i)) (frames i)
  let entry (i : Fin n) := entries[i.val]'(by simp [entries])
  if h : ∀ i, (entry i).isSome then some (fun i => (entry i).get (h i)) else none

theorem readRules?_iff (G : Presentation (arity S s ar)) (sites : Fin n ≃ G.Site)
    (sizes : Fin n → Nat) (frames : ∀ i, (G.rule (sites i)).frame = parameters s Γ (sizes i)) :
    readRules? s Γ G sites sizes frames = some rules ↔
      ∀ i, readRule? s Γ (G.rule (sites i)) (frames i) = some (rules i) := by
  unfold readRules?
  simp only [Array.getElem_ofFn, Fin.eta]
  split
  · rename_i h
    rw [Option.some.injEq, funext_iff]
    exact forall_congr' fun i => ⟨fun e => (Option.some_get (h i)).symm.trans (congrArg some e),
      fun e => Option.some.inj ((Option.some_get (h i)).trans e)⟩
  · rename_i h
    exact iff_of_false (by simp) (fun ok => h (fun i => by rw [ok i]; rfl))

theorem readRules?_sound (G : Presentation (arity S s ar)) (sites : Fin n ≃ G.Site)
    (sizes : Fin n → Nat) (frames : ∀ i, (G.rule (sites i)).frame = parameters s Γ (sizes i))
    (ok : readRules? s Γ G sites sizes frames = some rules) (i : Fin n) :
    G.rule (sites i) = (presentation rules s Γ).rule i :=
  readRule?_sound s Γ _ (frames i) ((readRules?_iff rules s Γ G sites sizes frames).mp ok i)

theorem readRules?_presentation :
    readRules? s Γ (presentation rules s Γ) (Equiv.refl (Fin n))
      (fun i => (rules i).vars) (fun _ => rfl) = some rules := by
  apply (readRules?_iff ..).mpr
  intro i
  exact readClause?_eq s Γ (rules i).premises (rules i).conclusion

/-- Recognition preserves all instances in every ambient frame. -/
theorem recognized_instances (G : Presentation (arity S s ar)) (sites : Fin n ≃ G.Site)
    (sizes : Fin n → Nat) (frames : ∀ i, (G.rule (sites i)).frame = parameters s Γ (sizes i))
    (ok : readRules? s Γ G sites sizes frames = some rules) (F : Frame S) :
    instances G F = instances (presentation rules s Γ) F := by
  have eq := readRules?_sound rules s Γ G sites sizes frames ok
  unfold instances
  congr 1
  funext y ps
  apply propext
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨i,rfl⟩ := sites.surjective j
    exact ⟨i, by rw [← eq i]; exact h⟩
  · rintro ⟨i,h⟩
    exact ⟨sites i, by rw [eq i]; exact h⟩

end Recognition

end GSLT

/-- The selected symbols in an object signature. Other constructors,
including binders, remain available inside arguments. -/
structure Vocabulary (ar : H → Nat) where
  syntaxTable : Theory
  base : tableWF syntaxTable = true
  noRules : syntaxTable.theorems = []
  objectSort : Nat
  claimSort : Nat
  objectDeclared : ∃ info, syntaxTable.sortSignature objectSort = some info
  provable : ∃ info, syntaxTable.sortSignature claimSort = some info ∧ info.provable = true
  symbol : H → Nat
  distinct : Function.Injective symbol
  declared : ∀ h, syntaxTable.termSignature (symbol h) =
    some ⟨List.replicate (ar h) (.regular objectSort ∅), claimSort, ∅⟩

namespace Vocabulary

variable (V : Vocabulary ar)

def atom (p : Atom ar Preterm) : Preterm :=
  Preterm.applyArgs (.term (V.symbol p.head)) (List.ofFn p.args)

theorem atom_injective : Function.Injective V.atom := by
  rintro ⟨h,a⟩ ⟨k,b⟩ same
  have eq := congrArg spine same
  simp only [atom, spine_applyArgs_term, Prod.mk.injEq, Preterm.term.injEq] at eq
  have hk := V.distinct eq.1
  subst k
  exact congrArg (Atom.mk h) (List.ofFn_injective eq.2)

def formals (k : Nat) : Context := List.replicate k (.regular V.objectSort ∅)

def schema {k : Nat} (p : Atom ar (Fin k)) : Preterm :=
  V.atom (p.map fun i => .var i.val)

def axiomOf (r : Clause ar) : TheoremDecl :=
  ⟨V.formals r.vars,r.premises.map V.schema,V.schema r.conclusion⟩

/-- Only the specified axioms enter the rule signature. -/
def compile (V : Vocabulary ar) (rules : Fin n → Clause ar) : Theory :=
  { V.syntaxTable with theorems := enumerate (fun i => V.axiomOf (rules i)) }

theorem rule_at (i : Fin n) :
    (V.compile rules).theoremSignature i.val = some (V.axiomOf (rules i)) :=
  lookup (fun j => V.axiomOf (rules j)) i

private theorem fits {k : Nat} {ctx : Context} {xs : Fin k → Preterm}
    (h : ∀ i, Preterm.HasType V.syntaxTable.termSignature ctx (xs i) [] V.objectSort) :
    List.Forall₂ (Preterm.FitsBinder V.syntaxTable.termSignature ctx)
      (List.ofFn xs) (V.formals k) := by
  induction k with
  | zero => simp [formals]
  | succ k ih =>
    rw [List.ofFn_succ, formals, List.replicate_succ]
    exact .cons (.regular (h 0)) (ih fun i => h i.succ)

theorem statement {ctx : Context} (x : Atom ar Preterm)
    (h : ∀ i, Preterm.HasType V.syntaxTable.termSignature ctx (x.args i) [] V.objectSort) :
    Preterm.IsStatement V.syntaxTable.sortSignature V.syntaxTable.termSignature ctx (V.atom x) := by
  obtain ⟨info,found,prov⟩ := V.provable
  exact ⟨V.claimSort, info, GSLTCompleteness.hasType_applyArgs_of_fits
    (V.declared x.head) (V.fits h), found, prov⟩

theorem formal_statement {k : Nat} (p : Atom ar (Fin k)) :
    Preterm.IsStatement V.syntaxTable.sortSignature V.syntaxTable.termSignature
      (V.formals k) (V.schema p) := by
  apply V.statement
  intro i
  exact Preterm.HasType.var (binder := .regular V.objectSort ∅) (by
    simp [formals])

theorem formals_wf (k : Nat) :
    Context.WellFormed V.syntaxTable.sortSignature (V.formals k) := by
  obtain ⟨_,found⟩ := V.objectDeclared
  suffices ∀ c, Context.Extension V.syntaxTable.sortSignature c (V.formals k) from this []
  intro c
  induction k generalizing c with
  | zero => exact .nil _
  | succ k ih =>
    rw [formals, List.replicate_succ]
    exact .cons (.regular found (by simp)) (ih _)

theorem axiom_checked (r : Clause ar) :
    TheoremDecl.check V.syntaxTable.sortSignature V.syntaxTable.termSignature (V.axiomOf r) = true := by
  apply (TheoremDecl.check_iff _ _ _).mpr
  refine ⟨V.formals_wf _,?_,V.formal_statement _⟩
  intro p hp
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
  exact V.formal_statement x

theorem table_checked : tableWF (V.compile rules) = true := by
  have source := V.base
  simp only [tableWF, Bool.and_eq_true, decide_eq_true_eq] at source
  refine Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨source.1.1.1, keys _⟩,source.1.2⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact V.axiom_checked (rules i)

theorem instantiate_atom {k : Nat} (p : Atom ar (Fin k)) (σ : Fin k → Preterm) :
    Preterm.Substitutes (Substitution.ofList (List.ofFn σ)) (V.schema p) (V.atom (p.map σ)) := by
  apply Preterm.Substitutes.applyArgs _ _ _ _ _ (.term _)
  have aux (m : Nat) (xs : Fin m → Fin k) :
      List.Forall₂ (Preterm.Substitutes (Substitution.ofList (List.ofFn σ)))
        (List.ofFn fun i => Preterm.var (xs i).val) (List.ofFn (σ ∘ xs)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ,List.ofFn_succ]
      exact .cons (.var (by simp [Substitution.ofList])) (ih fun i => xs i.succ)
  exact aux _ p.args

def instanceOf (r : Clause ar) (σ : Fin r.vars → Preterm) : TheoremInstance :=
  ⟨r.premises.map (fun p => V.atom (p.map σ)), V.atom (r.conclusion.map σ)⟩

theorem instantiate_clause (r : Clause ar) (σ : Fin r.vars → Preterm) {ctx : Context}
    (h : Substitution.Admissible V.syntaxTable.termSignature (V.formals r.vars) ctx (List.ofFn σ)) :
    TheoremDecl.Instantiates V.syntaxTable.termSignature ctx
      (V.axiomOf r) (List.ofFn σ) (V.instanceOf r σ) := by
  refine ⟨h,?_,V.instantiate_atom _ _⟩
  change List.Forall₂ _ (r.premises.map _) (r.premises.map _)
  generalize r.premises = ps
  induction ps with
  | nil => exact .nil
  | cons p ps ih => exact .cons (V.instantiate_atom p σ) ih

theorem instantiate_inv (r : Clause ar) {ctx : Context} {xs : List Preterm} {a : TheoremInstance}
    (step : TheoremDecl.Instantiates V.syntaxTable.termSignature ctx (V.axiomOf r) xs a) :
    ∃ σ, xs = List.ofFn σ ∧ a = V.instanceOf r σ := by
  have len : xs.length = r.vars := by
    simpa [axiomOf, formals] using step.admissible.length_eq
  obtain ⟨σ,rfl⟩ : ∃ f : Fin r.vars → Preterm, xs = List.ofFn f := by
    generalize r.vars = k at len ⊢
    subst k
    exact ⟨xs.get, (List.ofFn_get xs).symm⟩
  exact ⟨σ,rfl,step.deterministic (V.instantiate_clause r σ step.admissible)⟩

/-- A representation of the parameters in the selected public
context. No hypothesis about the source or target consequences occurs
in this data. A total reading handles extra MM0 instantiations. -/
structure Parameters (V : Vocabulary ar) (ctx : Context) (A : Type) where
  write : A → Preterm
  read : Preterm → A
  left : Function.LeftInverse read write
  typed : ∀ a, Preterm.HasType V.syntaxTable.termSignature ctx (write a) [] V.objectSort

variable {ctx : Context} (P : V.Parameters ctx A)

def encode (a : Atom ar A) : Preterm := V.atom (a.map P.write)

theorem assignment {k : Nat} (σ : Fin k → A) :
    Substitution.Admissible V.syntaxTable.termSignature
      (V.formals k) ctx (List.ofFn (P.write ∘ σ)) := by
  apply (Substitution.admissible_iff_typed_of_regular_formals _ _ _ _ ?_).mpr
  · exact V.fits fun i => P.typed (σ i)
  · intro b hb
    have := (List.mem_replicate.mp hb).2
    exact ⟨_,_,this⟩

def encoding : Encoding (theory rules A) (V.compile rules) ctx where
  statement := V.encode P
  faithful := V.atom_injective.comp (Atom.map_injective P.left.injective)
  typed x := V.statement _ fun i => P.typed (x.args i)
  realize := InferenceTheory.Translation.ofInstances (fun a => (ctx,V.encode P a)) (by
    rintro _ _ ⟨i,σ,rfl,rfl⟩
    have step : Step (V.compile rules) ctx
        (V.instanceOf (rules i) (P.write ∘ σ)).conclusion
        ((V.instanceOf (rules i) (P.write ∘ σ)).hypotheses.map (Prod.mk ctx)) :=
      .apply (V.rule_at rules i) (V.instantiate_clause (rules i) _ (V.assignment P σ))
    simpa only [instanceOf, List.map_map, Function.comp_def, encode, Atom.map] using step)
  conclusion _ := rfl

/-- Interpret the ordered arguments independently and leave the
predicate unchanged. Unencodable heads cannot assert anything. -/
def interpret (M : Atom ar A → Prop) (j : Context × Preterm) : Prop :=
  ∃ x : Atom ar Preterm, V.atom x = j.2 ∧ M (x.map P.read)

theorem interpret_atom (M : Atom ar A → Prop) (c : Context) (x : Atom ar Preterm) :
    V.interpret P M (c,V.atom x) ↔ M (x.map P.read) := by
  refine ⟨?_,fun h => ⟨x,rfl,h⟩⟩
  rintro ⟨y,e,h⟩
  exact V.atom_injective e ▸ h

theorem interpretation_closed {M : Atom ar A → Prop} (closed : (theory rules A).Closed M) :
    (named (V.compile rules)).Closed (V.interpret P M) := by
  rintro ⟨c,e⟩ ps r children
  change Step (V.compile rules) c e ps at r
  cases r with
  | @dummy s _ _ _ => exact children (c ++ [.bound s],e) List.mem_cons_self
  | @apply i decl args inst found ok =>
    obtain ⟨j,h⟩ := List.mem_ofFn.mp (list_lookup_mem found)
    have hd : V.axiomOf (rules j) = decl := congrArg Prod.snd h
    subst decl
    obtain ⟨σ,_,rfl⟩ := V.instantiate_inv _ ok
    apply (V.interpret_atom P M c _).mpr
    refine closed (ps := (rules j).premises.map (Atom.map (P.read ∘ σ))) ⟨j,_,rfl,rfl⟩ ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (V.interpret_atom P M c (x.map σ)).mp
      (children _ (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩))

theorem extendsModels : (V.encoding rules P).ExtendsModels := by
  intro M closed
  have eq (x : Atom ar A) (c : Context) :
      V.interpret P M (c,V.encode P x) ↔ M x := by
    rw [encode, V.interpret_atom]
    have left : P.read ∘ P.write = id := funext P.left
    rw [Atom.map_comp,left]
    rfl
  exact ⟨_,V.interpretation_closed rules P closed, fun x h c => (eq x c).mpr h,
    fun x => (eq x ctx).mp⟩

/-- Every checked proof reflects to a source derivation, and every
source derivation has a checked MM0 proof in the generated theory. -/
theorem checkable_iff (hc : Context.WellFormed V.syntaxTable.sortSignature ctx)
    (hyps : List (Atom ar A)) (x : Atom ar A) :
    (V.encoding rules P).Checkable hyps x ↔ (theory rules A).Derives (· ∈ hyps) x :=
  (V.encoding rules P).checkable_iff (V.table_checked rules) hc (V.extendsModels rules P) hyps x

theorem gslt_iff_checked {S : Signature} {s : S.Srt} {Γ : Ctx S} {F : Frame S}
    (P : V.Parameters ctx (Object S s Γ F)) (hc : Context.WellFormed V.syntaxTable.sortSignature ctx)
    (x : Atom ar (Object S s Γ F)) :
    (presentation rules s Γ).Holds (judgment s Γ x) ↔ (V.encoding rules P).Checkable [] x := by
  rw [V.checkable_iff rules P hc, holds_iff rules s Γ]
  simp [InferenceTheory.Holds]

section ChangeParameters

mutual

/-- Interpret the arguments of a relational proof in another collection
of objects. Keep the theorem identifiers and the ordered hypothesis
citations. Conversion in this definition-free fragment is reflexive. -/
def mapProof (f : Preterm → Preterm) : ProofWitness → ProofWitness
  | .hyp i => .hyp i
  | .theoremApp k args children =>
    .theoremApp k (args.map f) (mapProofs f children)
  | .conversion _ child => mapProof f child
termination_by structural p => p

def mapProofs (f : Preterm → Preterm) : List ProofWitness → List ProofWitness
  | [] => []
  | h :: t => mapProof f h :: mapProofs f t
termination_by structural ps => ps

end

variable {W : Vocabulary ar} {c : Context} (Q : W.Parameters c B)

/-- This uses the supplied MM0 proof itself, including intermediate
arguments absent from its public conclusion. Its source may contain
extra bound variables, all interpreted by the same map. -/
theorem mapProof_checks (f : Preterm → B) {source : Context}
    {xs : List (Atom ar Preterm)} {p : ProofWitness} {e : Preterm}
    (checked : p.Checks (V.compile rules).termSignature (V.compile rules).definitionSignature
      (V.compile rules).theoremSignature source (xs.map V.atom) e) :
    ∀ x, e = V.atom x →
      (mapProof (Q.write ∘ f) p).Checks (W.compile rules).termSignature
        (W.compile rules).definitionSignature (W.compile rules).theoremSignature c
        (xs.map fun y => W.encode Q (y.map f)) (W.encode Q (x.map f)) := by
  induction checked using ProofWitness.Checks.rec
      (motive_2 := fun children goals _ => ∀ ps : List (Atom ar Preterm), goals = ps.map V.atom →
        ProofWitness.ChecksList (W.compile rules).termSignature
          (W.compile rules).definitionSignature (W.compile rules).theoremSignature c
          (xs.map fun y => W.encode Q (y.map f)) (mapProofs (Q.write ∘ f) children)
          (ps.map fun y => W.encode Q (y.map f))) with
  | hyp lookup =>
    rintro x rfl
    rw [List.getElem?_map] at lookup
    obtain ⟨y,atY,same⟩ := Option.map_eq_some_iff.mp lookup
    obtain rfl := V.atom_injective same
    rw [mapProof]
    exact .hyp (by simp [atY])
  | @theoremApp i decl args children inst found applied _ ih =>
    obtain ⟨j,h⟩ := List.mem_ofFn.mp (list_lookup_mem found)
    have id : j.val = i := congrArg Prod.fst h
    have d : V.axiomOf (rules j) = decl := congrArg Prod.snd h
    subst i decl
    obtain ⟨σ,rfl,rfl⟩ := V.instantiate_inv _ applied
    intro x same
    obtain rfl := (V.atom_injective same).symm
    rw [mapProof, List.map_ofFn]
    let ψ := f ∘ σ
    refine ProofWitness.Checks.theoremApp
      (instantiation := W.instanceOf (rules j) (Q.write ∘ ψ))
      (W.rule_at rules j) (W.instantiate_clause _ _ (W.assignment Q ψ)) ?_
    have filled := ih ((rules j).premises.map (Atom.map σ)) (by
      simp only [instanceOf,List.map_map,Function.comp_def])
    rw [List.map_map] at filled
    exact filled
  | conversion converted _ ih =>
    have eq := converted.derives.eq_of_no_definitions (tableWF_defFree (V.table_checked rules))
    cases eq
    rw [mapProof]
    exact ih
  | nil =>
    rename_i ps h
    cases ps
    · exact .nil
    · cases h
  | cons _ _ head tail =>
    rename_i ps h
    cases ps with
    | nil => cases h
    | cons y ys =>
      obtain ⟨he,hs⟩ := List.cons.inj h
      rw [mapProofs]
      exact .cons (head y he) (tail ys hs)

/-- Rechecking an interpreted proof needs no dummies beyond the
target's own parameter context. -/
theorem transport {source : Context} {xs : List (Atom ar A)} {x : Atom ar A}
    {p : ProofWitness} (g : A → B)
    (ok : p.check (V.compile rules).termSignature (V.compile rules).definitionSignature
      (V.compile rules).theoremSignature source (xs.map (V.encode P)) (V.encode P x) = true) :
    (mapProof (Q.write ∘ g ∘ P.read) p).check (W.compile rules).termSignature
      (W.compile rules).definitionSignature (W.compile rules).theoremSignature c
      (xs.map fun y => W.encode Q (y.map g)) (W.encode Q (x.map g)) = true := by
  apply (ProofWitness.check_iff ..).mpr
  have sourceOK := (ProofWitness.check_iff ..).mp ok
  have transformed := V.mapProof_checks rules Q (g ∘ P.read)
    (xs := xs.map (Atom.map P.write)) (by
      rw [List.map_map]
      exact sourceOK) (x.map P.write) rfl
  simpa only [List.map_map,Function.comp_def,Atom.map_comp,P.left _] using transformed

end ChangeParameters

section Numbered

variable {S : Signature} [DecidableEq S.Srt] (N : Numbering S)
  (d p : S.Srt) (symbol : H → S.Op p)

omit [DecidableEq S.Srt] in
private theorem regular_arguments (code : S.Srt → Nat) (k : Nat) :
    arguments code (List.replicate k ([],d)) = List.replicate k (.regular (code d) ∅) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have empty (n : Nat) : (List.replicate n (([],d) : MetaArity S)).flatMap Prod.fst = [] := by
      induction n <;> simp_all only [List.replicate_zero, List.flatMap_nil,
        List.replicate_succ, List.flatMap_cons, List.nil_append]
    simp only [arguments, empty, boundPart, List.map_nil, List.nil_append] at ih
    rw [arguments, empty]
    simp [boundPart, List.replicate_succ, fields, ih]

/-- Generate the predicate declarations as part of the same numbered
binding signature as the object constructors. -/
def ofNumbering (inj : Function.Injective symbol)
    (shape : ∀ h, S.arity (symbol h) = List.replicate (ar h) ([],d)) :
    Vocabulary ar where
  syntaxTable := N.table (fun t => decide (t = p)) []
  base := N.syntax_wellFormed _
  noRules := rfl
  objectSort := (N.sort d).val
  claimSort := (N.sort p).val
  objectDeclared := ⟨_,N.sort_found _ _ d⟩
  provable := ⟨_,N.sort_found _ _ p,by simp [Numbering.info]⟩
  symbol h := (N.op ⟨p,symbol h⟩).val
  distinct := by
    intro i j h
    apply inj
    exact eq_of_heq (Sigma.mk.inj (N.op.injective (Fin.ext h))).2
  declared h := by
    rw [N.term_found]
    simp only [Numbering.entry, shape, constructor, regular_arguments]

end Numbered

section RoundTrip

open GSLTCompleteness

/-- Alpha-invariance is only needed of the parameter interpretation when
returning through native binders. Literal MM0 checking above needs none. -/
def Parameters.RespectsAlpha {V : Vocabulary ar} {ctx : Context} (P : V.Parameters ctx A) : Prop :=
  ∀ {c a b}, AlphaEq (V.compile rules) c a b → P.read a = P.read b

private theorem alpha_atom (stable : P.RespectsAlpha rules) {c : Context} {a b : Preterm}
    (eq : AlphaEq (V.compile rules) c a b) (x : Atom ar Preterm) (hx : V.atom x = a) :
    ∃ y, V.atom y = b ∧ y.map P.read = x.map P.read := by
  have sp := congrArg spine hx
  rw [atom,spine_applyArgs_term] at sp
  cases eq with
  | bvar => cases sp
  | rvar => cases sp
  | @term _ id decl xs ys known _ len _ child =>
    rw [spine_applyArgs_term] at sp
    obtain ⟨h, rfl⟩ := Prod.mk.inj sp
    obtain rfl := Preterm.term.inj h
    have d := Option.some.inj (known.symm.trans (V.declared x.head))
    subst decl
    change ys.length = (List.replicate (ar x.head) (Binder.regular V.objectSort ∅)).length at len
    rw [List.length_replicate] at len
    obtain ⟨args,rfl⟩ : ∃ f : Fin (ar x.head) → Preterm, ys = List.ofFn f := by
      generalize ar x.head = k at len ⊢
      subst k
      exact ⟨ys.get,(List.ofFn_get _).symm⟩
    refine ⟨⟨x.head,args⟩,rfl,?_⟩
    apply congrArg (Atom.mk x.head)
    funext i
    apply Eq.symm
    apply stable (c := c)
    exact child i.val V.objectSort ∅ (x.args i) (args i) []
      (by simp) (by simp) (by simp) (by simp [boundDeps,extractBoundPairs])

theorem alpha_closed (stable : P.RespectsAlpha rules) {M : Atom ar A → Prop}
    (closed : (theory rules A).Closed M) :
    ((named (V.compile rules)).saturate (read (V.compile rules))).Closed (V.interpret P M) := by
  intro x ps step children
  rcases step with r | ⟨a,rfl,eq⟩
  · exact V.interpretation_closed rules P closed r children
  have stable' : ∀ {c a b}, AlphaEq (V.compile rules) c a b →
      V.interpret P M (c,a) → V.interpret P M (c,b) := by
    rintro c u v eq ⟨a,h,ha⟩
    obtain ⟨b,hb,same⟩ := V.alpha_atom rules P stable eq a h
    exact ⟨b,hb,same.symm ▸ ha⟩
  exact (invariant (P := fun c a => V.interpret P M (c,a)) stable' eq).mp
    (children a List.mem_cons_self)

/-- A public question may use different spellings at different occurrences
of one object. Choose representatives by reading and writing its arguments.
Only the public atoms must round-trip up to renaming. Intermediate proof
terms need no normalization assumption. -/
theorem modulo_iff_representatives (stable : P.RespectsAlpha rules)
    (hyps : List (Atom ar Preterm)) (x : Atom ar Preterm)
    (same : ∀ a ∈ x :: hyps, read (V.compile rules) (ctx,V.atom a) =
      read (V.compile rules) (ctx,V.encode P (a.map P.read))) :
    Modulo (V.compile rules) ctx (hyps.map V.atom) (V.atom x) ↔
      (theory rules A).Derives (· ∈ hyps.map (Atom.map P.read)) (x.map P.read) := by
  rw [modulo_iff, ← saturation_iff]
  constructor
  · intro d
    apply (V.interpret_atom P _ ctx x).mp
    refine InferenceTheory.Closed.contains (V.alpha_closed rules P stable
      ((theory rules A).closed_derives (· ∈ hyps.map (Atom.map P.read)))) ?_ d
    rintro ⟨c,e⟩ h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (show e ∈ hyps.map V.atom from h)
    exact (V.interpret_atom P _ c y).mpr (.hyp (List.mem_map_of_mem hy))
  · intro d
    let N := named (V.compile rules)
    let q := read (V.compile rules)
    apply N.convert q (same x List.mem_cons_self).symm
    refine ((V.encoding rules P).realize.comp (N.toSaturation q)).derives ?_ d
    intro a h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact N.convert q (same y (List.mem_cons_of_mem _ hy)) (.hyp (List.mem_map_of_mem hy))

/-- Re-encode the public parameters without changing predicate heads or
hypothesis occurrences. The resulting declaration uses the chosen context. -/
def normalize (hyps : List (Atom ar Preterm)) (x : Atom ar Preterm) : TheoremDecl :=
  let emit (a : Atom ar Preterm) := V.encode P (a.map P.read)
  TheoremDecl.mk ctx (hyps.map emit) (emit x)

/-- If this change preserves the public readings, inference in the alpha
quotient is equivalent to literal MM0 checking of the resulting statement. -/
theorem normalized_check (stable : P.RespectsAlpha rules)
    (hc : Context.WellFormed V.syntaxTable.sortSignature ctx)
    (hyps : List (Atom ar Preterm)) (x : Atom ar Preterm)
    (same : ∀ a ∈ x :: hyps, read (V.compile rules) (ctx,V.atom a) =
      read (V.compile rules) (ctx,V.encode P (a.map P.read))) :
    let T := V.compile rules
    let d := V.normalize P hyps x
    Modulo T ctx (hyps.map V.atom) (V.atom x) ↔
      ∃ (ds : List Nat) (pf : ProofWitness),
        (∀ i ∈ ds, DummyAllowedVal T i) ∧
        pf.check T.termSignature T.definitionSignature T.theoremSignature
          (d.arguments ++ ds.map Binder.bound) d.hypotheses d.conclusion = true := by
  have h := (V.modulo_iff_representatives rules P stable hyps x same).trans
    (V.checkable_iff rules P hc _ _).symm
  unfold Encoding.Checkable at h
  rw [List.map_map] at h
  exact h

theorem modulo_iff_derives (stable : P.RespectsAlpha rules)
    (hyps : List (Atom ar A)) (x : Atom ar A) :
    Modulo (V.compile rules) ctx (hyps.map (V.encode P)) (V.encode P x) ↔
      (theory rules A).Derives (· ∈ hyps) x := by
  have inv : P.read ∘ P.write = id := funext P.left
  have round (a : Atom ar A) : (a.map P.write).map P.read = a := by
    rw [Atom.map_comp,inv]
    rfl
  have h := V.modulo_iff_representatives rules P stable (hyps.map (Atom.map P.write))
    (x.map P.write) (by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (show a ∈ (x :: hyps).map (Atom.map P.write) from ha)
      rw [round]
      rfl)
  have eq : Atom.map (ar := ar) P.read ∘ Atom.map P.write = id := funext round
  rw [List.map_map, List.map_map, eq, List.map_id, round] at h
  exact h

/-- The round trip uses the original MM0 reader. Its context and frame
are fixed for all queries. The same source judgment can be read in the
target presentation and has exactly its original consequences. -/
theorem roundtrip (P : V.Parameters ctx A) (hc : Context.WellFormed V.syntaxTable.sortSignature ctx)
    (stable : P.RespectsAlpha rules) (ground : GroundRegular ctx)
    (nonfree : binderSortsNonFree (V.compile rules) = true) :
    let T := V.compile rules
    ∃ (Δ : Ctx (mm0Sig T)) (env : VarEnv (mm0Sig T) Δ)
      (B : Frame (mm0Sig T)) (reg : RegMap T B),
      ctxBoundData T ctx = some ⟨Δ,env⟩ ∧ ctxRegularFrame T ctx = some ⟨B,reg⟩ ∧
      ∀ x : Atom ar A,
        ∃ (hd : MM0Head T) (t : Term (signature (mm0Sig T) B.arity) Δ hd.val),
          ReadsTerm reg env (V.encode P x) hd.val t ∧
          ((mm0Presentation T).Holds (B := B) ⟨hd,Δ,.cons t .nil⟩ ↔
            (theory rules A).Holds x) := by
  let T := V.compile rules
  have wf := V.table_checked rules
  have c : Context.WellFormed T.sortSignature ctx := hc
  obtain ⟨Δ,env,B,reg,hb,hr,readCtx⟩ := ctxReading_of_wf c
  refine ⟨Δ,env,B,reg,hb,hr,?_⟩
  intro x
  obtain ⟨r,info,typed,found,prov⟩ := (V.encoding rules P).typed x
  obtain ⟨ms,t,rfl,reads⟩ := ReadsTerm.of_hasType wf c readCtx typed
  let hd : MM0Head T := ⟨ms,info,found,prov⟩
  refine ⟨hd,t,reads,?_⟩
  have jump := derivesAlpha_nil_iff_holds wf nonfree c ground readCtx
    (regBijective_of_ctxRegularFrame hr) (hd := hd) typed reads
  have via := V.modulo_iff_derives rules P stable [] x
  rw [modulo_iff] at via
  exact jump.symm.trans (by simpa [InferenceTheory.Holds,encoding] using via)

/-- A public variable can stand for a parameter. Other target terms
are interpreted at a fixed parameter. The rules only copy arguments,
so this interpretation also validates unexpected instantiations. -/
def position (k : Nat) (a : Preterm) : Fin (k+1) :=
  match a with
  | .var i => if h : i < k+1 then ⟨i,h⟩ else 0
  | _ => 0

def publicParameters (k : Nat) : V.Parameters (V.formals (k+1)) (Fin (k+1)) where
  write i := .var i.val
  read := position k
  left i := by simp only [position, dite_eq_left i.isLt]
  typed i := Preterm.HasType.var (binder := .regular V.objectSort ∅)
    (by rw [formals,List.getElem?_replicate,ite_eq_left i.isLt])

theorem positions_stable (k : Nat) : (V.publicParameters k).RespectsAlpha rules := by
  intro c a b e
  change position k a = position k b
  cases e with
  | @bvar _ i j _ _ _ h => rw [show i = j from h]
  | rvar => rfl
  | @term _ tid _ xs ys =>
    have zero (args : List Preterm) : position k (Preterm.applyArgs (.term tid) args) = 0 := by
      have h := spine_applyArgs_term tid args
      generalize Preterm.applyArgs (.term tid) args = p at h ⊢
      cases p with
      | var => cases h
      | term => rfl
      | app => rfl
    rw [zero, zero]

theorem formals_ground (k : Nat) : GroundRegular (V.formals k) := by
  intro b mem s deps h
  obtain rfl := (List.mem_replicate.mp mem).2
  exact (Binder.regular.inj h).2.symm

end RoundTrip

end Vocabulary

/-- Relational schemata are natural in the parameter set. The map can
identify parameters. A disequality side condition would invalidate this law. -/
def reindex (f : A → B) : InferenceTheory.Translation (theory rules A) (theory rules B) :=
  InferenceTheory.Translation.ofInstances (Atom.map f) (by
    rintro _ _ ⟨i,σ,rfl,rfl⟩
    exact ⟨i,f ∘ σ,rfl,by rw [List.map_map]; rfl⟩)

theorem reindex_derives (f : A → B) {xs : List (Atom ar A)} {x : Atom ar A}
    (d : (theory rules A).Derives (· ∈ xs) x) :
    (theory rules B).Derives (· ∈ xs.map (Atom.map f)) (x.map f) :=
  (reindex rules f).derives (fun y hy => .hyp (List.mem_map.mpr ⟨y,hy,rfl⟩)) d

/-- Only the public parameters must survive a round trip. A derivation
may use other parameters, including witnesses to cuts. -/
theorem reindex_iff (xs : List (Atom ar A)) (x : Atom ar A) (f : A → B) (g : B → A)
    (left : ∀ a ∈ x :: xs, ∀ i, g (f (a.args i)) = a.args i) :
    (theory rules B).Derives (· ∈ xs.map (Atom.map f)) (x.map f) ↔
      (theory rules A).Derives (· ∈ xs) x := by
  refine ⟨?_,reindex_derives rules f⟩
  have fix (a : Atom ar A) (h : a ∈ x :: xs) : (a.map f).map g = a :=
    congrArg (Atom.mk a.head) (funext (left a h))
  intro d
  rw [← fix x List.mem_cons_self]
  refine (reindex rules g).derives ?_ d
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact .hyp (show (a.map f).map g ∈ xs by rw [fix a (List.mem_cons_of_mem _ ha)]; exact ha)

section Support

variable [DecidableEq A]

/-- The order of first occurrence assigns the public variables. -/
def support (ps : List (Atom ar A)) : List A :=
  (ps.flatMap (fun p => List.ofFn p.args)).reverse.dedup.reverse

/-- Use one generic parameter for a parameterless query, since a
clause may have a variable absent from its conclusion. -/
def width (ps : List (Atom ar A)) := (support ps).length - 1

def number (ps : List (Atom ar A)) (a : A) : Fin (width ps + 1) :=
  if h : a ∈ support ps then
    ⟨(support ps).idxOf a, by
      have := List.idxOf_lt_length_iff.mpr h
      unfold width
      omega⟩
  else 0

/-- Read a public variable in the original sequent. Only an unused
variable may need the default value. -/
def recover (ps : List (Atom ar A)) (defaultValue : A) (i : Fin (width ps + 1)) : A :=
  (support ps)[i.val]?.getD defaultValue

theorem recover_number (ps : List (Atom ar A)) (defaultValue : A)
    (a : Atom ar A) (mem : a ∈ ps) (i : Fin (ar a.head)) :
    recover ps defaultValue (number ps (a.args i)) = a.args i := by
  have h : a.args i ∈ support ps := by
    simpa only [support, List.mem_reverse, List.mem_dedup] using
      (show a.args i ∈ ps.flatMap (fun p => List.ofFn p.args) from
        List.mem_flatMap.mpr ⟨a,mem,List.mem_ofFn.mpr ⟨i,rfl⟩⟩)
  simp [recover, number, h, List.getElem?_idxOf h]

/-- Every numbered parameter in a sequent has exactly one source value.
If there are no occurrences the reserved parameter is the supplied witness. -/
theorem number_recover (ps : List (Atom ar A)) (a : A)
    (i : Fin (width ps + 1)) : number ps (recover ps a i) = i := by
  by_cases h : (support ps).length = 0
  · apply Fin.ext
    have le := i.isLt
    have lt := (number ps (recover ps a i)).isLt
    unfold width at le lt
    omega
  have far : i.val < (support ps).length := by
    have le := i.isLt
    unfold width at le
    omega
  let j : Fin (support ps).length := ⟨i.val,far⟩
  have given : recover ps a i = (support ps).get j := by simp [recover,j,far]
  have present := List.get_mem (support ps) j
  have nd : (support ps).Nodup := List.nodup_reverse.mpr (List.nodup_dedup _)
  rw [given]
  apply Fin.ext
  rw [number, dite_eq_left present]
  have index := congrArg Fin.val (nd.get_inj_iff.mp
    (List.idxOf_get (List.idxOf_lt_length_iff.mpr present)))
  exact index

/-- The parameter list recovers the *entire* public sequent, including
the order and multiplicity of assumptions. -/
theorem recover_public (ps : List (Atom ar A)) (defaultValue : A) :
    (ps.map (Atom.map (number ps))).map (Atom.map (recover ps defaultValue)) = ps := by
  rw [List.map_map]
  exact List.map_congr_left (g := id) (fun a ha =>
    congrArg (Atom.mk a.head) (funext (recover_number ps defaultValue a ha))) |>.trans
      (List.map_id _)

theorem support_iff (xs : List (Atom ar A)) (x : Atom ar A) (defaultValue : A) :
    let f := number (xs ++ [x])
    (theory rules (Fin (width (xs ++ [x]) + 1))).Derives
      (· ∈ xs.map (Atom.map f)) (x.map f) ↔ (theory rules A).Derives (· ∈ xs) x := by
  let ps := xs ++ [x]
  apply reindex_iff rules xs x (number ps) (recover ps defaultValue)
  intro a ha
  exact recover_number ps defaultValue a (by simpa [ps, or_comm] using ha)

/-- Compile without an encoding of the whole data universe. The context
only names the distinct parameters of the public sequent. -/
theorem finite_support_checked (V : Vocabulary ar) (xs : List (Atom ar A)) (x : Atom ar A)
    (defaultValue : A) :
    let f := number (xs ++ [x])
    (V.encoding rules (V.publicParameters (width (xs ++ [x])))).Checkable
      (xs.map (Atom.map f)) (x.map f) ↔ (theory rules A).Derives (· ∈ xs) x :=
  (V.checkable_iff rules _ (V.formals_wf _) _ _).trans (support_iff rules xs x defaultValue)

end Support

/-- Every checked proof between raw atoms gives an ordinary relational
consequence on *literal* MM0 preterms, regardless of auxiliary variables. -/
theorem Vocabulary.raw_consequence (V : Vocabulary ar) {source : Context}
    {xs : List (Atom ar Preterm)} {x : Atom ar Preterm} {p : ProofWitness}
    (checked : p.check (V.compile rules).termSignature (V.compile rules).definitionSignature
      (V.compile rules).theoremSignature source (xs.map V.atom) (V.atom x) = true) :
    (theory rules Preterm).Derives (· ∈ xs) x := by
  let ps := xs ++ [x]
  let q := V.publicParameters (width ps)
  have translated := V.mapProof_checks rules q (number ps) ((ProofWitness.check_iff ..).mp checked) x rfl
  apply (finite_support_checked rules V xs x (.var 0)).mp
  refine ⟨[],Vocabulary.mapProof (q.write ∘ number ps) p,by simp,?_⟩
  rw [List.map_nil,List.append_nil,List.map_map]
  exact (ProofWitness.check_iff ..).mpr translated

namespace Vocabulary

variable (V : Vocabulary ar)

section PublicTerms

variable {ctx : Context} (xs : List (Atom ar Preterm)) (x : Atom ar Preterm)
  (w : Preterm) (hw : Preterm.HasType V.syntaxTable.termSignature ctx w [] V.objectSort)
  (ht : ∀ a ∈ x :: xs, ∀ i, Preterm.HasType V.syntaxTable.termSignature ctx (a.args i) [] V.objectSort)

/-- The literal spellings in the question already supply a finite
interpretation. The witness is read only for a parameterless question. -/
private def spellings : V.Parameters ctx (Fin (width (xs ++ [x]) + 1)) where
  write := recover (xs ++ [x]) w
  read := number (xs ++ [x])
  left := number_recover _ _
  typed i := by
    unfold recover
    cases h : (support (xs ++ [x]))[i.val]? with
    | none => exact hw
    | some t =>
      have mem := List.mem_of_getElem? h
      simp only [support,List.mem_reverse,List.mem_dedup,List.mem_flatMap] at mem
      obtain ⟨a,ha,hm⟩ := mem
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hm
      exact ht a (by simpa [or_comm] using ha) k

include hw ht

private theorem spellings_fixed :
    let P := V.spellings xs x w hw ht
    let emit (a : Atom ar Preterm) := V.encode P (a.map P.read)
    xs.map emit = xs.map V.atom ∧ emit x = V.atom x := by
  let ps := xs ++ [x]
  let P := V.spellings xs x w hw ht
  have fix (a : Atom ar Preterm) (mem : a ∈ ps) :
      V.encode P (a.map P.read) = V.atom a :=
    congrArg V.atom (congrArg (Atom.mk a.head) (funext (recover_number ps w a mem)))
  exact ⟨List.map_congr_left fun a ha => fix a (List.mem_append_left _ ha), fix x (by simp [ps])⟩

/-- Reuse public arguments throughout a supplied proof. The expression
at each hypothesis and the conclusion stays literally unchanged. -/
theorem reuse_checks {source : Context} {p : ProofWitness}
    (ok : p.check (V.compile rules).termSignature (V.compile rules).definitionSignature
      (V.compile rules).theoremSignature source (xs.map V.atom) (V.atom x) = true) :
    (mapProof (recover (xs ++ [x]) w ∘ number (xs ++ [x])) p).check
      (V.compile rules).termSignature (V.compile rules).definitionSignature
        (V.compile rules).theoremSignature ctx (xs.map V.atom) (V.atom x) = true := by
  let ps := xs ++ [x]
  let P := V.spellings xs x w hw ht
  have mapped := V.mapProof_checks rules P (number ps) ((ProofWitness.check_iff ..).mp ok) x rfl
  obtain ⟨base,goal⟩ := V.spellings_fixed xs x w hw ht
  rw [← base, ← goal]
  exact (ProofWitness.check_iff ..).mpr mapped

/-- Literal consequence is exactly the ordinary relational theory on
MM0 spellings. When the public context supplies an object, the whole
proof fits that context without any extra names. -/
theorem raw_iff_checked :
    (theory rules Preterm).Derives (· ∈ xs) x ↔
      ∃ p : ProofWitness, p.check (V.compile rules).termSignature
        (V.compile rules).definitionSignature (V.compile rules).theoremSignature
        ctx (xs.map V.atom) (V.atom x) = true := by
  refine ⟨?_,fun ⟨_,ok⟩ => V.raw_consequence rules ok⟩
  intro d
  let ps := xs ++ [x]
  let P := V.spellings xs x w hw ht
  let Q := V.publicParameters (width ps)
  obtain ⟨ds,p,_,ok⟩ := (finite_support_checked rules V xs x w).mpr d
  have h := V.transport rules Q P id (xs := xs.map (Atom.map (number ps))) (x := x.map (number ps)) ok
  obtain ⟨base,goal⟩ := V.spellings_fixed xs x w hw ht
  rw [← base, ← goal]
  rw [List.map_map] at h
  exact ⟨_,h⟩

end PublicTerms

/-- If the object sort admits a temporary variable, one name always
suffices. It supplies the missing witness even for a nullary question. -/
theorem one_dummy_iff {ctx : Context} (xs : List (Atom ar Preterm)) (x : Atom ar Preterm)
    (allowed : GSLTCompleteness.DummyAllowedVal (V.compile rules) V.objectSort)
    (ht : ∀ a ∈ x :: xs, ∀ i, Preterm.HasType V.syntaxTable.termSignature ctx (a.args i) [] V.objectSort) :
    let T := V.compile rules
    (∃ (ds : List Nat) (p : ProofWitness),
      (∀ s ∈ ds, GSLTCompleteness.DummyAllowedVal T s) ∧
      p.check T.termSignature T.definitionSignature T.theoremSignature
        (ctx ++ ds.map Binder.bound) (xs.map V.atom) (V.atom x) = true) ↔
      ∃ p : ProofWitness, p.check T.termSignature T.definitionSignature T.theoremSignature
        (ctx ++ [.bound V.objectSort]) (xs.map V.atom) (V.atom x) = true := by
  constructor
  · rintro ⟨ds,p,_,ok⟩
    have var : Preterm.HasType V.syntaxTable.termSignature (ctx ++ [.bound V.objectSort])
        (.var ctx.length) [] V.objectSort :=
      .var (binder := .bound V.objectSort) (by simp)
    exact ⟨_,V.reuse_checks rules xs x _ var (fun a h i => (ht a h i).weakenContext _) ok⟩
  · rintro ⟨p,ok⟩
    exact ⟨[V.objectSort],p,by simpa using allowed,ok⟩

end Vocabulary

section Sorted

variable {I : Type} (slot : (h : H) → Fin (ar h) → I)
  (label : (i : Fin n) → Fin (rules i).vars → I) (domain : I → A → Prop)

/-- Sort checking is local. Every use of a schematic variable has
the same sort as that variable, including the uses in the conclusion. -/
def Compatible : Prop :=
  ∀ i, ∀ p ∈ (rules i).conclusion :: (rules i).premises,
    ∀ k, slot p.head k = label i (p.args k)

def Sorted (x : Atom ar A) : Prop :=
  ∀ k, domain (slot x.head k) (x.args k)

/-- Restrict rule instances to substitutions of the declared sorts. -/
abbrev sortedTheory : InferenceTheory where
  Judgment := Atom ar A
  rule y ps := ∃ (i : Fin n) (σ : Fin (rules i).vars → A),
    (∀ k, domain (label i k) (σ k)) ∧
    (rules i).conclusion.map σ = y ∧ (rules i).premises.map (Atom.map σ) = ps

/-- A proof with unrestricted intermediate parameters can be interpreted
at the prescribed sorts, provided each sort is inhabited. Each variable
is projected once at its declared sort. Public arguments stay fixed. -/
theorem sorted_iff (compatible : Compatible rules slot label)
    (inhabited : ∀ i, ∃ a, domain i a) (xs : List (Atom ar A)) (x : Atom ar A)
    (typed : ∀ p ∈ x :: xs, Sorted slot domain p) :
    (theory rules A).Derives (· ∈ xs) x ↔
      (sortedTheory rules label domain).Derives (· ∈ xs) x := by
  classical
  let project (i : I) (a : A) := if domain i a then a else (inhabited i).choose
  let read (p : Atom ar A) : Atom ar A := ⟨p.head, fun k => project (slot p.head k) (p.args k)⟩
  have fix (p : Atom ar A) (hp : p ∈ x :: xs) : read p = p := by
    refine congrArg (Atom.mk p.head) (funext fun k => ?_)
    exact ite_eq_left (typed p hp k)
  let back : InferenceTheory.Translation (theory rules A) (sortedTheory rules label domain) :=
    InferenceTheory.Translation.ofInstances read (by
      rintro _ _ ⟨i,σ,rfl,rfl⟩
      let τ (k : Fin (rules i).vars) := project (label i k) (σ k)
      have commute (p : Atom ar (Fin (rules i).vars))
          (hp : p ∈ (rules i).conclusion :: (rules i).premises) :
          p.map τ = read (p.map σ) := by
        refine congrArg (Atom.mk p.head) (funext fun k => ?_)
        exact congrArg (fun s => project s (σ (p.args k))) (compatible i p hp k).symm
      refine ⟨i,τ,?_,commute _ List.mem_cons_self,?_⟩
      · intro k
        unfold τ project
        split
        · assumption
        · exact (inhabited _).choose_spec
      · rw [List.map_map]
        exact List.map_congr_left fun p hp => commute p (List.mem_cons_of_mem _ hp))
  constructor
  · intro d
    rw [← fix x List.mem_cons_self]
    refine back.derives ?_ d
    exact fun p hp => .hyp (show read p ∈ xs by rw [fix p (List.mem_cons_of_mem _ hp)]; exact hp)
  · intro d
    refine InferenceTheory.Closed.contains (S := sortedTheory rules label domain)
      (M := (theory rules A).Derives (· ∈ xs)) ?_ (fun _ h => .hyp h) d
    rintro _ _ ⟨i,σ,_,rfl,rfl⟩ h
    exact .infer ⟨i,σ,rfl,rfl⟩ h

/-- One MM0 parameter sort suffices even for many-sorted relational
schemata. The public sequent must be checked at its original sorts. -/
theorem sorted_checked [DecidableEq A] (V : Vocabulary ar)
    (compatible : Compatible rules slot label) (inhabited : ∀ i, ∃ a, domain i a)
    (xs : List (Atom ar A)) (x : Atom ar A) (typed : ∀ p ∈ x :: xs, Sorted slot domain p)
    (defaultValue : A) :
    let f := number (xs ++ [x])
    (V.encoding rules (V.publicParameters (width (xs ++ [x])))).Checkable
      (xs.map (Atom.map f)) (x.map f) ↔
        (sortedTheory rules label domain).Derives (· ∈ xs) x :=
  (finite_support_checked rules V xs x defaultValue).trans
    (sorted_iff rules slot label domain compatible inhabited xs x typed)

end Sorted

section Canonical

variable {m : Nat} (a : Fin m → Nat)

/-- Two sorts, parameters and propositions. Only predicate symbols
construct propositions. This signature is independent of the object
language supplying the parameters. -/
abbrev predicates : Signature where
  Srt := Fin 2
  Op s := { _i : Fin m // s = 1 }
  arity i := List.replicate (a i.val) ([],0)

def predicateNumbers : Numbering (predicates a) where
  sorts := 2
  symbols := m
  sort := Equiv.refl _
  op := {
    toFun := fun p => p.2.val
    invFun := fun i => ⟨1,i,rfl⟩
    left_inv := by
      rintro ⟨s,⟨i,h⟩⟩
      change s = 1 at h
      subst s
      rfl
    right_inv := fun _ => rfl }

def canonical : Vocabulary a :=
  Vocabulary.ofNumbering (predicateNumbers a) 0 1 (fun i => ⟨i,rfl⟩)
    (fun _ _ h => congrArg Subtype.val h) (fun _ => rfl)

theorem canonical_nonfree (r : Fin n → Clause a) :
    GSLTCompleteness.binderSortsNonFree ((canonical a).compile r) = true :=
  (predicateNumbers a).nonFree (fun s => decide (s = 1)) (enumerate fun i => (canonical a).axiomOf (r i))

variable (r : Fin n → Clause a)

theorem canonical_checked : tableWF ((canonical a).compile r) = true :=
  (canonical a).table_checked r

/-- A public sequent of the contextual GSLT is derivable precisely when
the generated MM0 table admits a proof from the translated assumptions. -/
theorem open_presentation_iff {S : Signature} {s : S.Srt} {Γ : Ctx S} {F : Frame S}
    [DecidableEq (Object S s Γ F)] (xs : List (Atom a (Object S s Γ F)))
    (x : Atom a (Object S s Γ F)) (defaultValue : Object S s Γ F) :
    let V := canonical a
    let ps := xs ++ [x]
    (instances (presentation r s Γ) F).Derives
      (· ∈ xs.map (judgment s Γ)) (judgment s Γ x) ↔
      (V.encoding r (V.publicParameters (width ps))).Checkable
        (xs.map (Atom.map (number ps))) (x.map (number ps)) :=
  (open_instances_iff r s Γ xs x).trans
    (finite_support_checked r (canonical a) xs x defaultValue).symm

/-- Compile a recognized GSLT without supplying any rule bodies outside
the presentation. The equivalence applies to the original GSLT. -/
theorem recognized_iff {S : Signature} [DecidableEq S.Srt] [∀ t, DecidableEq (S.Op t)]
    (s : S.Srt) (Γ : Ctx S) (G : Presentation (arity S s a)) (sites : Fin n ≃ G.Site)
    (sizes : Fin n → Nat) (frames : ∀ i, (G.rule (sites i)).frame = parameters s Γ (sizes i))
    (ok : readRules? s Γ G sites sizes frames = some r)
    {F : Frame S} [DecidableEq (Object S s Γ F)] (xs : List (Atom a (Object S s Γ F)))
    (x : Atom a (Object S s Γ F)) (defaultValue : Object S s Γ F) :
    let V := canonical a
    let ps := xs ++ [x]
    (instances G F).Derives (· ∈ xs.map (judgment s Γ)) (judgment s Γ x) ↔
      (V.encoding r (V.publicParameters (width ps))).Checkable
        (xs.map (Atom.map (number ps))) (x.map (number ps)) := by
  have eq := recognized_instances r s Γ G sites sizes frames ok F
  have same := (InferenceTheory.mk.inj eq).2 |> eq_of_heq
  have changeRules := congrArg (fun rel : Judgment (arity S s a) F → List (Judgment (arity S s a) F) → Prop =>
    (InferenceTheory.mk _ rel).Derives (· ∈ xs.map (judgment s Γ (F := F)))
      (judgment s Γ (F := F) x)) same
  exact (iff_of_eq changeRules).trans (open_presentation_iff a r xs x defaultValue)

/-- Literal checks of the canonical table and derivations of the actual
contextual GSLT agree. Its object sort may have binding constructors. -/
theorem presentation_iff {S : Signature} {s : S.Srt} {Γ : Ctx S} {F : Frame S}
    [DecidableEq (Object S s Γ F)] (x : Atom a (Object S s Γ F))
    (defaultValue : Object S s Γ F) :
    let V := canonical a
    (presentation r s Γ).Holds (judgment s Γ x) ↔
      (V.encoding r (V.publicParameters (width [x]))).Checkable [] (x.map (number [x])) := by
  rw [holds_iff]
  simpa [InferenceTheory.Holds] using
    (finite_support_checked r (canonical a) [] x defaultValue).symm

/-- For any covering call representation, the mathematical Transform
answer relation and the MM0 proof checker answer the same public query. -/
theorem transform_iff {S : Signature} {s : S.Srt} {Γ : Ctx S} {F : Frame S}
    [DecidableEq (Object S s Γ F)] (x : Atom a (Object S s Γ F))
    (defaultValue : Object S s Γ F) {Q Y : Type} [DecidableEq Y]
    (label : Q → Y → Judgment (arity S s a) F) (covers : ∀ j, ∃ q v, label q v = j)
    (q : Q) (v : Y) (target : label q v = judgment s Γ x) :
    let V := canonical a
    ((presentation r s Γ).firings label).calls.leastModel q v ↔
      (V.encoding r (V.publicParameters (width [x]))).Checkable [] (x.map (number [x])) := by
  rw [(presentation r s Γ).transform_iff_holds label covers, target]
  exact presentation_iff a r x defaultValue

/-- Compile, read back via MM0's own presentation, and compare the
judgments. This is a relative result for one public query. The signature
and inference table depend only on the language. The public variable
context depends on the query. -/
theorem roundtrip {S : Signature} {s : S.Srt} {Γ : Ctx S} {F : Frame S}
    [DecidableEq (Object S s Γ F)] (x : Atom a (Object S s Γ F))
    (defaultValue : Object S s Γ F) :
    let V := canonical a
    let T := V.compile r
    let k := width [x]
    let c := V.formals (k+1)
    let e := V.encode (V.publicParameters k) (x.map (number [x]))
    ∃ (Δ : Ctx (mm0Sig T)) (env : VarEnv (mm0Sig T) Δ)
      (B : Frame (mm0Sig T)) (reg : RegMap T B)
      (hd : MM0Head T) (t : Term (signature (mm0Sig T) B.arity) Δ hd.val),
      ctxBoundData T c = some ⟨Δ,env⟩ ∧ ctxRegularFrame T c = some ⟨B,reg⟩ ∧
      ReadsTerm reg env e hd.val t ∧
      ((mm0Presentation T).Holds (B := B) ⟨hd,Δ,.cons t .nil⟩ ↔
        (presentation r s Γ).Holds (judgment s Γ x)) := by
  let V := canonical a
  let k := width [x]
  obtain ⟨Δ,env,B,reg,hb,hr,all⟩ :=
    V.roundtrip r (V.publicParameters k) (V.formals_wf _)
      (V.positions_stable r k) (V.formals_ground _) (canonical_nonfree a r)
  obtain ⟨hd,t,reads,iff⟩ := all (x.map (number [x]))
  refine ⟨Δ,env,B,reg,hd,t,hb,hr,reads,iff.trans ?_⟩
  rw [holds_iff]
  simpa [InferenceTheory.Holds] using support_iff r [] x defaultValue

/-- The round trip with assumptions uses MM0's own hypothesis mechanism.
Read each translated assumption in its original position, then compare the
resulting native judgment with open consequence in the source. -/
theorem open_roundtrip {S : Signature} {s : S.Srt} {Γ : Ctx S} {F : Frame S}
    [DecidableEq (Object S s Γ F)] (xs : List (Atom a (Object S s Γ F)))
    (x : Atom a (Object S s Γ F)) (defaultValue : Object S s Γ F) :
    let V := canonical a
    let T := V.compile r
    let k := width (xs ++ [x])
    let c := V.formals (k+1)
    let e := V.encode (V.publicParameters k) ∘ Atom.map (ar := a) (number (xs ++ [x]))
    ∃ (Δ : Ctx (mm0Sig T)) (env : VarEnv (mm0Sig T) Δ)
      (B : Frame (mm0Sig T)) (reg : RegMap T B)
      (js : List (Judgment (mm0JudgeArity T) B))
      (hd : MM0Head T) (t : Term (signature (mm0Sig T) B.arity) Δ hd.val),
      ctxBoundData T c = some ⟨Δ,env⟩ ∧ ctxRegularFrame T c = some ⟨B,reg⟩ ∧
      List.Forall₂ (fun h j => ∃ u, j = ⟨j.head, Δ, .cons u .nil⟩ ∧
        ReadsTerm reg env h j.head.val u) (xs.map e) js ∧
      ReadsTerm reg env (e x) hd.val t ∧
      ((withHypotheses (mm0Presentation T) B js).Holds
        (B := emptyFrame (signature (mm0Sig T) B.arity))
        (freezeJudgment ⟨hd,Δ,.cons t .nil⟩) ↔
        (instances (presentation r s Γ) F).Derives
          (· ∈ xs.map (judgment s Γ)) (judgment s Γ x)) := by
  intro V T k c e
  let f := number (xs ++ [x])
  let P := V.publicParameters k
  let E := V.encoding r P
  let d := TheoremDecl.mk c (xs.map e) (e x)
  have hc : Context.WellFormed T.sortSignature c := V.formals_wf _
  have well : TheoremDecl.check T.sortSignature T.termSignature d = true := by
    apply (TheoremDecl.check_iff ..).mpr
    refine ⟨hc,?_,E.typed (x.map f)⟩
    intro h hh
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hh
    exact E.typed (p.map f)
  obtain ⟨Δ,env,B,reg,js,hd,t,hb,hr,read,reads,jump⟩ :=
    read_declaration (V.table_checked r) (canonical_nonfree a r) well (V.formals_ground _)
  have via := V.modulo_iff_derives r P (V.positions_stable r k) (xs.map (Atom.map f)) (x.map f)
  rw [List.map_map] at via
  exact ⟨Δ,env,B,reg,js,hd,t,hb,hr,read,reads,
    jump.trans (via.trans ((support_iff r xs x defaultValue).trans
      (open_instances_iff r s Γ xs x).symm))⟩

end Canonical

section Proofs

variable {S : Signature} {s : S.Srt} {Γ : Ctx S} {F : Frame S}
  {ctx : Context} (V : Vocabulary ar) (P : V.Parameters ctx A)
  (f : Object S s Γ F → A) (hs : List (Atom ar (Object S s Γ F)))

/-- Each reference points to an occurrence, even for equal hypotheses. -/
abbrev Citation (j : Judgment (arity S s ar) F) :=
  Σ i : Fin hs.length, PLift (judgment s Γ (hs.get i) = j)

/-- Direct proof transport. Each source step becomes one theorem application
and each hypothesis uses its original position. -/
def emit {j : Judgment (arity S s ar) F} :
    DerivFrom (presentation rules s Γ) F (Citation hs) j → ProofWitness
  | .prem h => .hyp h.1.val
  | .rule i σ children =>
    .theoremApp i.val (List.ofFn fun k => P.write (f (σ k)))
      (List.ofFn fun k => emit (children k))

private theorem checkChildren {t : Theory} {c : Context} {hyps : List Preterm}
    {k : Nat} {children : Fin k → ProofWitness} {goals : List Preterm}
    (len : goals.length = k)
    (checks : ∀ i : Fin k, ProofWitness.Checks t.termSignature t.definitionSignature
      t.theoremSignature c hyps (children i) (goals.get (i.cast len.symm))) :
    ProofWitness.ChecksList t.termSignature t.definitionSignature t.theoremSignature c hyps
      (List.ofFn children) goals := by
  induction k generalizing goals with
  | zero =>
    have := List.eq_nil_of_length_eq_zero len
    subst goals
    rw [List.ofFn_zero]
    exact .nil
  | succ k ih =>
    cases goals with
    | nil => cases len
    | cons h t =>
      rw [List.ofFn_succ]
      exact .cons (checks 0) (ih (Nat.succ.inj len) (fun i => checks i.succ))

theorem emit_checks {j : Judgment (arity S s ar) F}
    (d : DerivFrom (presentation rules s Γ) F (Citation hs) j) :
    ∀ x, judgment s Γ x = j →
      ProofWitness.Checks (V.compile rules).termSignature (V.compile rules).definitionSignature
        (V.compile rules).theoremSignature ctx (hs.map (fun p => V.encode P (p.map f)))
        (emit rules V P f hs d) (V.encode P (x.map f)) := by
  induction d with
  | prem h =>
    intro x e
    have same := judgment_injective s Γ (e.trans h.2.down.symm)
    subst x
    rw [emit]
    apply ProofWitness.Checks.hyp
    simp
  | rule i σ children ih =>
    intro x e
    let site : Fin n := i
    let args : Fin (rules site).vars → Object S s Γ F := σ
    have same := judgment_injective s Γ
      (e.trans (instantiate_pattern s Γ args (rules site).conclusion))
    subst x
    rw [emit]
    let inst := V.instanceOf (rules site) (P.write ∘ (f ∘ args))
    refine ProofWitness.Checks.theoremApp (instantiation := inst) (V.rule_at rules site)
      (V.instantiate_clause _ _ (V.assignment P (f ∘ args))) ?_
    have len : inst.hypotheses.length =
        ((presentation rules s Γ).rule i).premises.length := by
      change ((rules site).premises.map _).length = ((rules site).premises.map _).length
      erw [List.length_map,List.length_map]
    refine checkChildren (t := V.compile rules) len ?_
    intro k
    have lt : k.val < (rules site).premises.length := by
      have h := k.isLt
      change k.val < ((rules site).premises.map (pattern s Γ)).length at h
      simpa using h
    let p := (rules site).premises[k.val]
    have atSite : ((presentation rules s Γ).rule i).premises.get k = pattern s Γ p := by
      change ((rules site).premises.map (pattern s Γ)).get k = _
      erw [List.get_eq_getElem, List.getElem_map]
    have h := ih k (p.map args) (by
      rw [atSite]
      exact (instantiate_pattern s Γ args p).symm)
    simp only [inst, Vocabulary.instanceOf, List.get_eq_getElem, List.getElem_map]
    exact h

/-- The witness is executable, including its indices and arguments.
It needs no extra MM0 dummies for relational inferences. -/
theorem emit_accepted (x : Atom ar (Object S s Γ F))
    (d : DerivFrom (presentation rules s Γ) F (Citation hs) (judgment s Γ x)) :
    ProofWitness.check (V.compile rules).termSignature (V.compile rules).definitionSignature
        (V.compile rules).theoremSignature ctx (hs.map (fun p => V.encode P (p.map f)))
        (emit rules V P f hs d) (V.encode P (x.map f)) = true :=
  (ProofWitness.check_iff ..).mpr (emit_checks rules V P f hs d x rfl)

theorem mapProofs_map (f : Preterm → Preterm) (ps : List ProofWitness) :
    Vocabulary.mapProofs f ps = ps.map (Vocabulary.mapProof f) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [Vocabulary.mapProofs,List.map_cons,ih]

/-- On emitted proofs, changing the parameters either before or after
transport produces the same witness, down to each premise occurrence. -/
theorem mapProof_emit {W : Vocabulary ar} {c : Context} (Q : W.Parameters c B)
    (g : A → B) {j : Judgment (arity S s ar) F}
    (d : DerivFrom (presentation rules s Γ) F (Citation hs) j) :
    Vocabulary.mapProof (Q.write ∘ g ∘ P.read) (emit rules V P f hs d) =
      emit rules W Q (g ∘ f) hs d := by
  induction d with
  | prem => rfl
  | rule i σ k ih =>
    rw [emit,emit,Vocabulary.mapProof,mapProofs_map,List.map_ofFn,List.map_ofFn]
    congr 1
    · exact congrArg List.ofFn (funext fun l => congrArg Q.write (congrArg g (P.left _)))
    · exact congrArg List.ofFn (funext ih)

end Proofs

end Mettapedia.Languages.MM0.RelationalPresentation
