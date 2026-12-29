module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.IndependentPaths
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.AnsweredRules

/-!
# A test for the paths that rules ask for

A map that passes the test for closed statements acts on answers if each
path premise of a source rule is at a sort where the paths of the receiver
compose. The test reads the premises of every rule at every depth. A path
premise passes at a sort made of names alone. It does not pass at a sort
that is a parameter of the rule, unless the receiver has no collections,
since a caller can choose a sort that a collection occurs in.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx expand_subst)
open DependentJudgments IndCompiler.Contextual
open Motion (Goal Query observe)

/-- Every question that the premises open is an instance of a goal that the
declaration contains, at its own depth. -/
theorem DependentJudgments.Motion.PremiseForm.opened {ds : DependentJudgments.Signature}
    {P : {k : Nat} → Goal ds k → Bool} {m : Nat} (p : Motion.PremiseForm ds m) (yes : p.every P)
    (j : Nat) {n : Nat} (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n))
    {q : Motion.Sequent ds} (mem : q ∈ (p.branchAt j σ Γ hs).children) :
    ∃ (k : Nat) (g : Goal ds k) (τ : Assignment k q.depth),
      P g ∧ q.goal = Motion.Guard.instanceAt τ g := by
  induction p generalizing n j with
  | empty => simp [branchAt,Motion.together,Motion.Tasks.all] at mem
  | both p r left right =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp yes
    simp only [branchAt,Motion.together,Motion.Tasks.all,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.mem_append] at mem
    rcases mem with mem | mem
    · exact left one j σ Γ hs mem
    · exact right two j σ Γ hs mem
  | goal g =>
    obtain rfl := List.mem_singleton.mp (show q ∈ [_] from mem)
    exact ⟨_,g,σ,yes,rfl⟩
  | fresh a p ih => exact ih yes _ _ _ _ mem
  | assuming h p ih => exact ih yes _ _ _ _ mem
  | each k a xs p ih =>
    simp only [branchAt,Motion.eachApplied,Motion.visit] at mem
    split at mem
    · split at mem
      · simp only [Motion.members,Motion.Tasks.all,List.mem_flatMap,List.mem_map] at mem
        obtain ⟨_,⟨x,_,rfl⟩,mem⟩ := mem
        exact ih yes _ _ _ _ mem
      · cases mem
    · cases mem
  | entry a ys p ih =>
    simp only [branchAt,Motion.entry] at mem
    split at mem
    · exact ih yes _ _ _ _ mem
    · cases mem

namespace FamilyReading.Receiving

open Program (Reads Shows)
open Motion.Display (fixedSort fixed_instance)
open Motion (Caller GivenGoals HasRequests)

variable {A B : Program} {a : ActionOf A B} {h : Hop} {k n : Nat}

/-- The final input of a declared path service is its source.
Test its type in the original telescope, before instantiation. -/
def namedInput (a : ActionOf A B) (d : DependentJudgments.Declaration) : Bool :=
  if d.header.observation == .path then
    if bound : d.header.inputs.length - 1 < d.count then
      B.orderly && fixedSort B.root (expand a.val.symbols (d.telescope.lookup (Fin.rev ⟨_,bound⟩)))
    else false
  else true

private theorem named_input (formed : B.root.Formed)
    (yes : A.root.judgments.all (namedInput a)) (q : A.Claim)
    (named : A.NamedPath q.val) : B.Composable (a.claim q) := by
  obtain ⟨q,ok⟩ := q
  obtain ⟨m,Γ,hs,c,l,r,read,rfl⟩ := named
  obtain ⟨u,v,first,_,h⟩ := (Service.observation_iff c _).mp read
  rcases h with ⟨_,bad⟩ | ⟨kind,eq⟩ | ⟨_,_,bad⟩
  · cases bad
  · cases eq
    have test := List.all_eq_true.mp yes _ (List.get_mem A.root.judgments c.index)
    rw [namedInput,kind] at test
    simp only [beq_self_eq_true,ite_true] at test
    split at test
    · rename_i bound
      rw [Service.endpoint,dite_eq_left bound] at first
      have same := Option.some.inj first
      subst l
      obtain ⟨ordered,fixed⟩ := Bool.and_eq_true_iff.mp test
      apply Program.composable_of_test formed
      change B.composesAt (expand a.val.symbols (subst c.values
        ((A.root.judgments.get c.index).telescope.lookup (Fin.rev ⟨_,bound⟩)))) = true
      rw [expand_subst]
      exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
        ⟨ordered,(Bool.and_eq_true_iff.mp (fixed_instance fixed _)).1⟩))
    · contradiction
  · cases bad

/-- Each path premise of a rule, at any depth, goes to a sort made of names
where the paths of the receiver compose. -/
def pathInputs (a : ActionOf A B) : Bool :=
  B.scalar || A.root.judgments.all (namedInput a) &&
    (List.finRange A.root.source.sites.length).all fun i =>
    (Motion.rootForm A.root i).any fun p => p.every fun
      | .path x _ => B.orderly && fixedSort B.root (expand a.val.symbols x.type)
      | _ => true

theorem path_inputs (formed : B.root.Formed) (yes : pathInputs a) : PathInputs a := by
  rcases Bool.or_eq_true_iff.mp yes with plain | both
  · exact .of_retypes (Program.retypes_of_scalar plain)
  · obtain ⟨names,each⟩ := Bool.and_eq_true_iff.mp both
    refine ⟨?_,named_input formed names⟩
    intro i n Γ hs σ q mem
    obtain ⟨p,form,every⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp each i (List.mem_finRange _))
    have inside : q.val ∈ (p.branch σ Γ hs).children := by
      rw [← Motion.rootForm_branch form]
      exact mem
    clear mem
    apply Program.composable_of_test formed
    obtain ⟨⟨d,Δ,ks,g'⟩,ok⟩ := q
    obtain ⟨m,g,τ,test,rfl⟩ : ∃ (m : Nat) (g : Goal A.root.judgments m) (τ : Assignment m d),
        _ ∧ g' = Motion.Guard.instanceAt τ g := p.opened every 0 σ Γ hs inside
    cases g with
    | path x y =>
      obtain ⟨orderly,fixed⟩ := Bool.and_eq_true_iff.mp test
      change B.composesAt (expand a.val.symbols (subst τ x.type)) = true
      rw [expand_subst]
      exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
        ⟨orderly,(Bool.and_eq_true_iff.mp (fixed_instance fixed _)).1⟩))
    | _ => rfl

/-- Agreement on every claim transports both sources of path requests. -/
theorem PathInputs.of_agreement {b : ActionOf A B} (paths : PathInputs a)
    (same : ∀ q : A.Claim, a.claim q = b.claim q) : PathInputs b where
  rule i _ Γ hs σ q mem := by
    rw [← same]
    exact paths.rule i Γ hs σ q mem
  named q name := by
    rw [← same]
    exact paths.named q name

/-- A named reachability call has a checked image exactly when its
two transported states are connected. This is an existence result:
different source paths can have the same endpoints. -/
theorem PathInputs.checked_named_iff (paths : PathInputs a)
    {q : A.Claim} {x y : A.State} (named : A.NamedPath q.val)
    (ends : observe q.val = .path x.val y.val) :
    (∃ w, B.checked (a.claim q,w)) ↔ B.Reaches (a.state x) (a.state y) := by
  have mapped : observe (a.claim q).val = .path (a.state x).val (a.state y).val := by
    rw [ActionOf.shape,ends]
    rfl
  have start := paths.named q named (a.state x) (a.state y) mapped
  rw [start.path_answer mapped,← B.found_iff]
  constructor
  · rintro ⟨w,ok⟩
    obtain ⟨n,issued⟩ := (B.checked_iff _).mp ok
    exact ⟨n,w,issued⟩
  · rintro ⟨n,w,issued⟩
    exact ⟨w,(B.checked_iff _).mpr ⟨n,issued⟩⟩

#print axioms PathInputs.checked_named_iff

/-! ### Maps through paths -/

namespace Interleaved

/-- An answer, which is one proof unless the question is about a step. -/
def Ready (B : Program) (q : B.Claim) : Prop :=
  Reads (.any B) q ∧ ((∀ x y, observe q.val ≠ .step x y) → B.closed q)

/-- The answers to the premises of a rule can be used as premises. -/
theorem ready_inputs (paths : PathInputs a) {i : A.root.Index} {Γ : Context n}
    {hs : List (Call A.root.judgments n)} {σ : Assignment (A.root.atIndex i).size n}
    (used : Motion.Tasks.Holds A.root.entry (Available a (Reads (.any B)))
      (Motion.applyAt (A.root.atIndex i) Γ hs σ).obligations) :
    Motion.Tasks.Holds A.root.entry (Available a (Ready B))
      (Motion.applyAt (A.root.atIndex i) Γ hs σ).obligations := by
  refine ⟨used.1,used.2.1,fun p mem => ?_⟩
  obtain ⟨ok,test,send⟩ := used.2.2 p mem
  exact ⟨ok,test,fun pos => ⟨send pos,(paths.rule i Γ hs σ ⟨p,ok⟩ mem).proof (send pos)⟩⟩

theorem ready_premise {m : Nat} {Γ : Context n} {hs : List (Call A.root.judgments n)}
    {σ : Assignment m n} {p : Goal A.root.judgments m}
    (kind : plain p) (given : Available a (Ready B) ⟨_,Γ,hs,p.atSub σ⟩) :
    Motion.Established B ⟨_,expandCtx a.val.symbols Γ,hs.map a.val.call,
      (a.val.goal p).atSub (a.val.arguments σ)⟩ := by
  obtain ⟨ok,_,ready⟩ := given
  rw [← a.val.goal_subst]
  refine ⟨a.property.sequent ok,?_⟩
  let q : A.Claim := ⟨⟨_,Γ,hs,p.atSub σ⟩,ok⟩
  have ordinary : Plain A q := by
    constructor
    · cases p <;> first | rfl | cases kind
    · intro x y seen
      cases p <;> contradiction
  exact (ready ordinary.1).2 ((plain_image a q).mpr ordinary).2

/-- An instance of a rule whose premises are ready has an answer. -/
theorem ready_instance (read : action h A B = some a.val) (yes : checked a h k)
    (formed : B.root.Formed) (i : A.root.Index) (Γ : Context n)
    (hs : List (Call A.root.judgments n)) (σ : Assignment (A.root.atIndex i).size n) :
    let f := Motion.applyAt (A.root.atIndex i) Γ hs σ
    Motion.Tasks.Holds A.root.entry (Available a (Ready B)) f.obligations →
    ∀ ok, Reads (.any B) (a.claim ⟨f.result,ok⟩) := by
  intro f used ok
  have parents {ps} (written : HasRequests (A.root.atIndex i) ps) :
      GivenGoals B (sourceGoals a ps) (expandCtx a.val.symbols Γ) (hs.map a.val.call)
        (a.val.arguments σ) := by
    intro p present
    obtain ⟨g,list,rfl⟩ := List.mem_map.mp present
    obtain ⟨mem,kind⟩ := List.mem_filter.mp list
    exact ready_premise kind (written.children used g mem)
  have result : (a.claim ⟨f.result,ok⟩).val =
      ⟨_,expandCtx a.val.symbols Γ,hs.map a.val.call,
        (a.val.goal (A.root.atIndex i).conclusion).atSub (a.val.arguments σ)⟩ := by
    simp only [ActionOf.claim,f,Motion.applyAt,OpenAction.sequent,a.val.goal_subst]
  have scope := (Caller.supplied used).mapped a
  obtain ⟨rows,_,every⟩ := written_rows yes
  have own := List.all_eq_true.mp every i (List.mem_finRange _)
  simp only [Bool.or_eq_true] at own
  rcases own with (written | direct) | inferred
  · obtain ⟨_,parsed,route⟩ := at_site written
    exact route.atCaller formed scope (parents parsed) _ result
  · obtain ⟨plan,_⟩ := direct_from (result := Ready B) (fun _ given => given.2) read direct
    exact .proved (Program.closed_by_instance (plan.at_instance Γ hs σ used))
  · obtain ⟨_,parsed,test⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp inferred).2
    exact delivers test formed scope (parents (Motion.rootRequests_sound parsed)) _ result

/-- Maps through paths act on answers under the condition on the paths that
the rules of the source ask for. -/
theorem acts (read : action h A B = some a.val) (yes : checked a h k)
    (formed : B.root.Formed) (d : Independent a) (paths : PathInputs a) : Acts a := by
  refine Relative.acts (R := .any B) ?_ (grant d)
  have give : PositiveImages.Receives a (.any B) (Available a (Reads (.any B))) :=
    fun _ ⟨ok,_,send⟩ => ⟨ok,send⟩
  refine PositiveImages.advance give ?_
  rintro ⟨q,ok⟩ ⟨i,n,Γ,hs,σ,rfl,ready⟩
  exact ready_instance read yes formed i Γ hs σ (ready_inputs paths ready) ok

/-- Each declaration receives precisely the premises required at
that occurrence. Only a path used as a premise needs to compose. -/
theorem ready_images (read : action h A B = some a.val) (yes : checked a h k)
    (formed : B.root.Formed) (d : Independent a) (paths : PathInputs a) :
    PositiveImages a (.any B) where
  site i _ Γ hs σ ready ok := by
    refine ready_instance read yes formed i Γ hs σ (ready_inputs paths ?_) ok
    exact ⟨ready.1,ready.2.1,fun p mem => by
      obtain ⟨used,done,res⟩ := ready.2.2 p mem
      exact ⟨used,fun _ => done,res⟩⟩
  extra q use granted each := grant d q use granted
    fun y mem => ⟨fun _ => (each y mem).1,(each y mem).2⟩

end Interleaved

end FamilyReading.Receiving

end Mettapedia.GSLT.Compilation.Correctness
