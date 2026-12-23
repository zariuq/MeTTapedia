module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.InterleavedPaths

/-!
# Path interpretations without position premises

At an isolated stage no permission can demand an individual
step inside another constructor. A whole path may then implement
an action, including a path supplied as a hypothesis. A declared
rule image retains precedence over a search for a suitable one.
The receiving sort condition permits a composite path to supply a
single path premise.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Interleaved

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Program (Reads)
open Motion (Caller Goal GivenGoals RuleTree HasRequests)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)


variable {m n : Nat} {A B : Program} {a : ActionOf A B} {Δ : Context m}
    {inputs : List (Goal B.root.judgments m)} {k : Nat}
    {h : Hop}

def follows (B : Program) (Δ : Context m) (ps : List (Goal B.root.judgments m)) (k : Nat) :
    Goal B.root.judgments m → Bool
  | .step x y => connect B Δ ps k (reduce x) (reduce y)
  | g => fires B Δ ps k g

theorem delivers {Γ : Context n} {σ : Assignment m n}
    {hs : List (Call B.root.judgments n)} {g : Goal B.root.judgments m}
    (seen : follows B Δ inputs k g) (formed : B.root.Formed)
    (call : Caller B.root.entry B.root.judgments Δ Γ hs σ)
    (prior : GivenGoals B inputs Γ hs σ) (q : B.Claim)
    (read : q.val = ⟨_,Γ,hs,g.atSub σ⟩) : Reads (.any B) q := by
  cases g with
  | step => exact answer seen formed call prior q read
  | _ => exact Derivation.atCaller (.tree (fired seen)) formed call prior q read

def inferredAt (a : ActionOf A B) (rows : List (String × Atom)) (k : Nat)
    (i : A.root.Index) : Bool :=
  let r := A.root.atIndex i
  ((rewriteName (A.root.original i)).bind fun name => rows.lookup name).isNone &&
    (Motion.rootRequests A.root i).any fun ps =>
      follows B (expandCtx a.val.symbols r.telescope) (sourceGoals a ps) k
        (a.val.goal r.conclusion)

def checked (a : ActionOf A B) (h : Hop) (k : Nat) : Bool :=
  (rewritePairs A h).toOption.any fun rows =>
    (List.finRange A.root.source.sites.length).all fun i =>
      checkAt a rows k i || directAt a rows k i || inferredAt a rows k i

theorem finish (sorts : B.Retypes) (q : B.Claim)
    (answer : Reads (.any B) q) (whole : ∀ x y, observe q.val ≠ .step x y) : B.closed q := by
  cases answer with
  | proved done => exact done
  | path seen go => exact (Program.path_answer sorts seen).mp go
  | step seen _ => exact absurd seen (whole _ _)

theorem premise {Γ : Context n} {hs : List (Call A.root.judgments n)}
    {σ : Assignment m n} {p : Goal A.root.judgments m} (sorts : B.Retypes)
    (kind : plain p) (given : Available a (Reads (.any B)) ⟨_,Γ,hs,p.atSub σ⟩) :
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
  exact finish sorts _ (ready ordinary.1) ((plain_image a q).mpr ordinary).2

theorem instanceAt (read : action h A B = some a.val) (yes : checked a h k)
    (formed : B.root.Formed) (sorts : B.Retypes) (i : A.root.Index) (Γ : Context n)
    (hs : List (Call A.root.judgments n)) (σ : Assignment (A.root.atIndex i).size n) :
    let f := Motion.applyAt (A.root.atIndex i) Γ hs σ
    Motion.Tasks.Holds A.root.entry (Available a (Reads (.any B))) f.obligations →
    ∀ ok, Reads (.any B) (a.claim ⟨f.result,ok⟩) := by
  intro f used ok
  have parents {ps} (written : HasRequests (A.root.atIndex i) ps) :
      GivenGoals B (sourceGoals a ps) (expandCtx a.val.symbols Γ) (hs.map a.val.call)
        (a.val.arguments σ) := by
    intro p present
    obtain ⟨g,list,rfl⟩ := List.mem_map.mp present
    obtain ⟨mem,kind⟩ := List.mem_filter.mp list
    exact premise sorts kind (written.children used g mem)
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
  · obtain ⟨plan,_⟩ := direct_from (finish sorts) read direct
    exact .proved (Program.closed_by_instance (plan.at_instance Γ hs σ used))
  · obtain ⟨_,parsed,test⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp inferred).2
    exact delivers test formed scope (parents (Motion.rootRequests_sound parsed)) _ result

/-- No position can turn the image of a path back into a request
for a single step. A provider may still use the equations of its row. -/
structure Independent (a : ActionOf A B) : Prop where
  quiet : ∀ k x y, A.child k x ≠ some y
  display : ∀ x y, Program.Shows y x → Program.Shows (a.claim y) (a.claim x)
  field : ∀ x y i, A.grants x (.inr (.inr (.inr i,y))) →
    B.closed (a.claim y) → B.closed (a.claim x)
  row : ∀ x i j ps, A.grants x (.inr (.inl (.inr (i,j,ps)))) →
    ∃ l m qs, B.grants (a.claim x) (.inr (.inl (.inr (l,m,qs)))) ∧
      ∀ z ∈ qs, ∃ y ∈ ps, z = a.claim y

theorem of_isolated (d : SequenceData a) (formed : B.root.Formed) (quiet : isolated A) :
    Independent a := by
  refine ⟨fun k _ _ => no_child quiet k,d.display,d.field formed,?_⟩
  intro q i j ps granted
  obtain ⟨s,here,_⟩ := (A.provider_iff .modulo q i j ps).mp granted
  simp [List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp quiet).1] at here

theorem of_services (s : Services a) (quiet : ∀ k x y, A.child k x ≠ some y) :
    Independent a := by
  refine ⟨quiet,s.display,?_,s.row⟩
  intro x y i grant input
  obtain ⟨_,ok⟩ := s.field x y i grant
  refine Program.closed_by_use ok fun v mem => ?_
  cases List.mem_singleton.mp mem
  exact input

theorem equation {q : A.Claim} {x y} (eq : observe q.val = .equation x y)
    (ready : Relative a (Reads (.any B)) q) : B.closed (a.claim q) := by
  have got := ready.2 (positive_observed (by rw [eq]; nofun))
  exact (Reads.other_iff (by intro s t; rw [ActionOf.shape,eq]; nofun)
    (by intro s t; rw [ActionOf.shape,eq]; nofun)).mp got

theorem grant (d : Independent a)
    (q : A.Claim) (use : A.Use) (granted : A.grants q use)
    (available : ∀ y ∈ A.premises use, Relative a (Reads (.any B)) y)
    (_pos : positive A q) : Reads (.any B) (a.claim q) := by
  rcases use with ⟨key,c,ps,y,rs⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
  · exact (d.quiet key _ _ (A.central granted)).elim
  · obtain ⟨_,x,y,path,equal⟩ := (A.conversion_iff .modulo q law).mp granted
    obtain ⟨left,right⟩ := (Motion.path_points path).mp q.property
    refine .path (x := a.state ⟨x,left⟩) (y := a.state ⟨y,right⟩)
      (by rw [ActionOf.shape,path]; rfl) (.of_conversion ((B.law_iff (a.claim law) ?_).mpr
        (equation equal (available law List.mem_cons_self))))
    rw [ActionOf.shape,equal]
    rfl
  · obtain ⟨s,_,served⟩ := (A.provider_iff .modulo q i j ps).mp granted
    obtain ⟨_,_,_,now,parents⟩ := d.row q i j ps granted
    refine .proved (Program.closed_by_use now fun z mem => ?_)
    obtain ⟨p,hp,rfl⟩ := parents z mem
    obtain ⟨_,_,seen⟩ := Service.premise_equation served (List.mem_map_of_mem hp)
    exact equation seen (available p hp)
  · have old : Program.Shows r q := ⟨fuel,Program.display_iff.mp granted⟩
    exact (available r List.mem_cons_self).2 (Permissions.shown old) |>.displayed_any
      (d.display q r old)
  · obtain ⟨_,_,child⟩ := (A.congruence_iff .modulo q r i).mp granted
    obtain ⟨_,_,seen⟩ := equationContext_equation child
    exact .proved (d.field q r i granted (equation seen (available r List.mem_cons_self)))

theorem supports (read : action h A B = some a.val) (yes : checked a h k)
    (formed : B.root.Formed) (sorts : B.Retypes) (d : Independent a) : Supports a := by
  refine Relative.supports (result := Reads (.any B)) (fun _ done => .proved done)
    (fun q plain proof => finish sorts q proof plain.2) ?_ (grant d)
  have give : PositiveImages.Receives a (.any B) (Available a (Reads (.any B))) :=
    fun _ ⟨ok,_,send⟩ => ⟨ok,send⟩
  refine PositiveImages.advance give ?_
  rintro ⟨q,ok⟩ ⟨i,n,Γ,hs,σ,rfl,ready⟩
  exact instanceAt read yes formed sorts i Γ hs σ ready ok

theorem images (read : action h A B = some a.val) (d : SequenceData a)
    (formed : B.root.Formed) (quiet : isolated A) (yes : checked a h k) :
    PositiveImages a (.any B) where
  site i _ Γ hs σ ready ok := by
    apply instanceAt read yes formed
      (Program.retypes_of_plain d.terms (scalar_heads d.scalar)) i Γ hs σ _ ok
    exact ⟨ready.1,ready.2.1,fun p mem => by
      obtain ⟨used,done,res⟩ := ready.2.2 p mem
      exact ⟨used,fun _ => done,res⟩⟩
  extra q use granted each := grant (of_isolated d formed quiet) q use granted
    fun y mem => ⟨fun _ => (each y mem).1,(each y mem).2⟩

#print axioms supports
#print axioms images

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Interleaved
