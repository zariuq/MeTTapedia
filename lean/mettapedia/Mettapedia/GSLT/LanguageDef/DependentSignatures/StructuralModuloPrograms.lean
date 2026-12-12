module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralConvertedPrograms
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralTreeFolds
public import Mettapedia.GSLT.LanguageDef.TierLattice
import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles

/-!
# Counting dependent Transform reactions modulo root equations

Install both orientations of each equation and the specified orientation of
each rewrite. A reaction performs zero or more equation firings, one rewrite,
and zero or more equation firings. Each firing receives its own finite
candidate list. The equations generate the equivalence closure used by
`DependentSignatures.modulo`.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralModuloPrograms
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions
open StructuralConvertedPrograms (wire)
section General
variable {H : Type} {n : Nat} {R : Rules H}

/-- The converse has its own left pattern and starts at the right-hand sort. -/
def converse (s : Schema H) : Schema H :=
  ⟨s.arity,s.telescope,s.right,s.left,s.rightType,s.leftType⟩

theorem converse_qualified (s : Schema H) (h : s.Qualified R) : (converse s).Qualified R :=
  ⟨h.right,h.left,.symm _ _ h.conversion⟩

def equations (E : List (Schema H)) := E ++ E.map converse

theorem instances_equations (E : List (Schema H)) (good : ∀ s ∈ E, s.Qualified R)
    (Γ : Ctx H n) (A x y : Tm H n) :
    InstanceAt R {r | r ∈ equations E} Γ A x y ↔
      Relation.SymmGen (InstanceAt R {r | r ∈ E} Γ A) x y := by
  constructor
  · rintro ⟨r,inRows,σ,typed,src,dst,display⟩
    rcases List.mem_append.mp inRows with front | back
    · exact Or.inl ⟨r,front,σ,typed,src,dst,display⟩
    · obtain ⟨s,member,rfl⟩ := List.mem_map.mp back
      exact Or.inr ⟨s,member,σ,typed,dst,src,
        .trans _ _ _ (.symm _ _ ((good s member).conversion.substitute σ)) display⟩
  · rintro (⟨s,h,σ,typed,left,right,disp⟩ | ⟨s,h,σ,typed,left,right,disp⟩)
    · exact ⟨s,List.mem_append_left _ h,σ,typed,left,right,disp⟩
    · exact ⟨converse s,List.mem_append_right _ (List.mem_map.mpr ⟨s,h,rfl⟩),σ,typed,right,left,
        .trans _ _ _ ((good s h).conversion.substitute σ) disp⟩

/-- An explicitly scheduled list of finite choices. Each successive instruction
is run on all current rows, preserving every branch of its finite computation. -/
def follow {I : Type} (step : I → Expr → List Expr) : List I → Expr → List Expr
  | [],x => [x]
  | i::is,x => (step i x).flatMap (follow step is)

private theorem follow_iff {S I : Type} (row : S → Expr) (step : I → Expr → List Expr)
    (r : S → S → Prop) (one : ∀ s z, (∃ i, z ∈ step i (row s)) ↔ ∃ t, r s t ∧ row t = z)
    (s : S) (z : Expr) :
    (∃ code, z ∈ follow step code (row s)) ↔ ∃ t, Relation.ReflTransGen r s t ∧ row t = z := by
  constructor
  · rintro ⟨code,hit⟩
    induction code generalizing s with
    | nil =>
      obtain rfl := List.mem_singleton.mp hit
      exact ⟨s,.refl,rfl⟩
    | cons i rest ih =>
      obtain ⟨mid,first,last⟩ := List.mem_flatMap.mp hit
      obtain ⟨t,edge,rfl⟩ := (one s mid).mp ⟨i,first⟩
      obtain ⟨u,path,atEnd⟩ := ih t last
      exact ⟨u,path.head edge,atEnd⟩
  · rintro ⟨t,path,rfl⟩
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[],.head _⟩
    | head edge _ ih =>
      obtain ⟨i,hit⟩ := (one _ _).mpr ⟨_,edge,rfl⟩
      obtain ⟨rest,finished⟩ := ih
      exact ⟨i::rest,List.mem_flatMap.mpr ⟨_,hit,finished⟩⟩

variable (codec : KernelAuthority.Checker.PartialCodec H Pattern) (scalars : PatternCodec.ScalarCodecs)
variable (D : StructuralConversionCode.RootDecoder R.computation) (E P : List (Schema H)) (Γ : Ctx H n)
variable [DecidableEq H] [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]

abbrev Pool (rows : List (Schema H)) := List (Receipts.Instance D rows Γ)

/-- The installed schemas depend only on the selected inventory. The scheduler
supplies an ordinary finite list and each gate validates its own row. -/
def fire (rows : List (Schema H)) (offered : Pool D Γ rows) (x : Expr) :=
  Executable.successors (StructuralConvertedPrograms.hooks codec scalars D rows Γ (fun _ _ => offered))
    (StructuralConvertedPrograms.emitted codec scalars rows) x

/-- The same individual firing is an actual singleton-to-singleton Transform
reaction of an installed schema. No converse of a target transition is used. -/
theorem fire_on_transform (rows : List (Schema H)) (offered : Pool D Γ rows) (A s : Tm H n) (z : Expr) :
    z ∈ fire codec scalars D Γ rows offered ((wire codec scalars).store (A,s)) ↔
      ∃ r ∈ StructuralConvertedPrograms.emitted codec scalars rows,
        RelationStep (StructuralConvertedPrograms.hooks codec scalars D rows Γ (fun _ _ => offered)).relates
          r.rule {(wire codec scalars).store (A,s)} {z} :=
  (StructuralConvertedPrograms.program_exact codec scalars D rows Γ (fun _ _ => offered) A s z).trans
    (StructuralConvertedPrograms.transform_firing codec scalars D rows Γ (fun _ _ => offered) A s z).symm

private theorem fire_iff (rows : List (Schema H)) (formed : FormationSensitive.ContextFormation R Γ)
    (A s : Tm H n) (z : Expr) :
    (∃ p, z ∈ fire codec scalars D Γ rows p ((wire codec scalars).store (A,s))) ↔
      ∃ t, InstanceAt R {r | r ∈ rows} Γ A s t ∧ (wire codec scalars).store (A,t) = z := by
  constructor
  · rintro ⟨p,hit⟩
    obtain ⟨_,c,_,_,t,ok,last⟩ := (StructuralConvertedPrograms.program_exact codec scalars D rows Γ _ A s z).mp hit
    exact ⟨t,(Receipts.instance_iff D rows formed A s t).mpr ⟨c,ok⟩,last⟩
  · rintro ⟨t,edge,rfl⟩
    obtain ⟨supply,hit⟩ := (StructuralConvertedPrograms.source_iff codec scalars D rows Γ formed A s t).mp edge
    obtain ⟨_,c,_,_,v,ok,same⟩ := (StructuralConvertedPrograms.program_exact codec scalars D rows Γ supply A s _).mp hit
    exact ⟨[c],(StructuralConvertedPrograms.program_exact codec scalars D rows Γ (fun _ _ => [c]) A s _).mpr
      ⟨c.index,c,.head _,rfl,v,ok,same⟩⟩

abbrev equationPass := follow (fire codec scalars D Γ (equations E))

theorem equation_pass_iff (formed : FormationSensitive.ContextFormation R Γ)
    (good : ∀ e ∈ E, e.Qualified R) (A s : Tm H n) (z : Expr) :
    (∃ code, z ∈ equationPass codec scalars D E Γ code ((wire codec scalars).store (A,s))) ↔
      ∃ t, Equated R {e | e ∈ E} Γ A s t ∧ (wire codec scalars).store (A,t) = z := by
  unfold Equated
  rw [← Relation.EqvGen.reflTransGen_symmGen (r := InstanceAt R {e | e ∈ E} Γ A)]
  refine follow_iff (fun t : Tm H n => (wire codec scalars).store (A,t)) (fire codec scalars D Γ (equations E))
    (Relation.SymmGen (InstanceAt R {e | e ∈ E} Γ A)) ?_ s z
  intro x out
  refine (fire_iff codec scalars D Γ (equations E) formed A x out).trans ?_
  exact exists_congr fun y => and_congr_left fun _ => instances_equations E good Γ A x y

/-- One observation has two equality schedules surrounding exactly one rewrite.
An empty itinerary is reflexive; an equality-only change requires opting for
the separate equation pass. -/
structure Round where
  before : List (Pool D Γ (equations E))
  rewrite : Pool D Γ P
  after : List (Pool D Γ (equations E))

def reaction (r : Round D E P Γ) (x : Expr) :=
  (equationPass codec scalars D E Γ r.before x).flatMap fun a =>
    (fire codec scalars D Γ P r.rewrite a).flatMap (equationPass codec scalars D E Γ r.after)

theorem reaction_iff (formed : FormationSensitive.ContextFormation R Γ) (good : ∀ e ∈ E, e.Qualified R)
    (A s : Tm H n) (z : Expr) :
    (∃ r, z ∈ reaction codec scalars D E P Γ r ((wire codec scalars).store (A,s))) ↔
      ∃ t, (modulo R {e | e ∈ E} {p | p ∈ P} Γ A).Step s t ∧ (wire codec scalars).store (A,t) = z := by
  constructor
  · rintro ⟨r,hit⟩
    obtain ⟨u,before,more⟩ := List.mem_flatMap.mp hit
    obtain ⟨v,move,after⟩ := List.mem_flatMap.mp more
    obtain ⟨a,eq1,rfl⟩ := (equation_pass_iff codec scalars D E Γ formed good A s u).mp ⟨_,before⟩
    obtain ⟨b,rule,rfl⟩ := (fire_iff codec scalars D Γ P formed A a v).mp ⟨_,move⟩
    obtain ⟨t,eq2,last⟩ := (equation_pass_iff codec scalars D E Γ formed good A b z).mp ⟨_,after⟩
    exact ⟨t,⟨a,b,eq1,rule,eq2⟩,last⟩
  · rintro ⟨t,⟨a,b,eq1,rule,eq2⟩,rfl⟩
    obtain ⟨pre,first⟩ := (equation_pass_iff codec scalars D E Γ formed good A s _).mpr ⟨a,eq1,rfl⟩
    obtain ⟨rw,middle⟩ := (fire_iff codec scalars D Γ P formed A a _).mpr ⟨b,rule,rfl⟩
    obtain ⟨post,last⟩ := (equation_pass_iff codec scalars D E Γ formed good A b _).mpr ⟨t,eq2,rfl⟩
    exact ⟨⟨pre,rw,post⟩,List.mem_flatMap.mpr ⟨_,first,List.mem_flatMap.mpr ⟨_,middle,last⟩⟩⟩


abbrev itinerary := follow (reaction codec scalars D E P Γ)

abbrev object (A : Tm H n) := fiber R {e | e ∈ E} {p | p ∈ P} Γ A

private theorem object_reaction (A : Tm H n) (formed : Formed R Γ A)
    (eg : ∀ e ∈ E, e.Qualified R) (pg : ∀ p ∈ P, p.Qualified R)
    (x : (object (R := R) E P Γ A).Term) (z : Expr) :
    (∃ r, z ∈ reaction codec scalars D E P Γ r ((wire codec scalars).store (A,x.val))) ↔
      ∃ y : (object (R := R) E P Γ A).Term, (object (R := R) E P Γ A).Step x y ∧
        (wire codec scalars).store (A,y.val) = z := by
  obtain ⟨u,hu,typing⟩ := formed
  refine (reaction_iff codec scalars D E P Γ typing.context eg A x.val z).trans ?_
  constructor
  · rintro ⟨t,move,eq⟩
    have typed := step_preserves R {e | e ∈ E} {p | p ∈ P} Γ A eg pg ⟨u,hu,typing⟩ move
    exact ⟨⟨t,typed.2⟩,move,eq⟩
  · rintro ⟨y,step,eq⟩; exact ⟨y.val,step,eq⟩

/-- The length counts only rewrites. Each equality schedule remains separately
visible in the supplied witness. A finite itinerary offers finitely many
actual certificates in total. -/
theorem count_iff (A : Tm H n) (formed : Formed R Γ A)
    (eg : ∀ e ∈ E, e.Qualified R) (pg : ∀ p ∈ P, p.Qualified R)
    (k : Nat) (x : (object (R := R) E P Γ A).Term) (z : Expr) :
    (∃ schedule : List (Round D E P Γ), schedule.length = k ∧
      z ∈ itinerary codec scalars D E P Γ schedule ((wire codec scalars).store (A,x.val))) ↔
      ∃ y : (object (R := R) E P Γ A).Term, TierLattice.StepsIn (object (R := R) E P Γ A) k x y ∧
        (wire codec scalars).store (A,y.val) = z := by
  induction k generalizing x with
  | zero =>
    constructor
    · rintro ⟨code,len,ok⟩
      obtain rfl := List.length_eq_zero_iff.mp len
      exact ⟨x,.zero _, (List.mem_singleton.mp ok).symm⟩
    · rintro ⟨y,path,rfl⟩
      cases path
      exact ⟨[],rfl,.head _⟩
  | succ k ih =>
    constructor
    · rintro ⟨code,len,ok⟩
      cases code with
      | nil => cases len
      | cons r rest =>
        obtain ⟨mid,first,last⟩ := List.mem_flatMap.mp ok
        obtain ⟨u,move,rfl⟩ := (object_reaction codec scalars D E P Γ A formed eg pg x mid).mp ⟨r,first⟩
        obtain ⟨v,path,eq⟩ := (ih u).mp ⟨rest,Nat.succ.inj len,last⟩
        exact ⟨v,.succ move path,eq⟩
    · rintro ⟨y,path,rfl⟩
      cases path with
      | @succ _ _ u _ move rest =>
        obtain ⟨r,first⟩ := (object_reaction codec scalars D E P Γ A formed eg pg x _).mpr ⟨u,move,rfl⟩
        obtain ⟨later,len,last⟩ := (ih u).mpr ⟨_,rest,rfl⟩
        exact ⟨r::later,congrArg Nat.succ len,List.mem_flatMap.mpr ⟨_,first,last⟩⟩

private theorem multi_iff_count (S : GSLT) (x y : S.Term) :
    S.MultiStep x y ↔ ∃ k, TierLattice.StepsIn S k x y := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨0,.zero _⟩
    | step move _ ih => obtain ⟨k,rest⟩ := ih; exact ⟨k+1,.succ move rest⟩
  · rintro ⟨_,p⟩
    induction p with
    | zero => exact .refl _
    | succ move _ ih => exact .step move ih

/-- Full finite reach in the actual typed GSLT, including the zero-reaction
case. A bare equation path counts as a separate observation. -/
theorem fiber_reach_iff (A : Tm H n) (formed : Formed R Γ A)
    (eg : ∀ e ∈ E, e.Qualified R) (pg : ∀ p ∈ P, p.Qualified R)
    (x y : (object (R := R) E P Γ A).Term) :
    (fiber R {e | e ∈ E} {p | p ∈ P} Γ A).MultiStep x y ↔
      ∃ schedule, (wire codec scalars).store (A,y.val) ∈ itinerary codec scalars D E P Γ schedule
        ((wire codec scalars).store (A,x.val)) := by
  rw [multi_iff_count]
  constructor
  · rintro ⟨k,steps⟩
    obtain ⟨rs,_,ok⟩ := (count_iff codec scalars D E P Γ A formed eg pg k x _).mpr ⟨y,steps,rfl⟩
    exact ⟨rs,ok⟩
  · rintro ⟨rs,ok⟩
    obtain ⟨t,steps,same⟩ := (count_iff codec scalars D E P Γ A formed eg pg rs.length x _).mp ⟨rs,rfl,ok⟩
    have eq : t = y := Subtype.ext (congrArg Prod.snd ((wire codec scalars).injective same))
    exact ⟨_,eq ▸ steps⟩


/-- Enlarge the offered list without altering the installed schemas.
Canonical-input soundness handles arbitrary raw intermediate rows. -/
theorem fire_mono (rows : List (Schema H)) {small large : Pool D Γ rows} (included : small ⊆ large) (x : Expr) :
    fire codec scalars D Γ rows small x ⊆ fire codec scalars D Γ rows large x := by
  intro z hit
  obtain ⟨a,s,rfl⟩ := StructuralConvertedPrograms.canonical_input codec scalars D rows Γ (fun _ _ => small) _ _ hit
  obtain ⟨i,c,has,id,t,ok,ends⟩ := (StructuralConvertedPrograms.program_exact codec scalars D rows Γ
    (fun _ _ => small) a s z).mp hit
  exact (StructuralConvertedPrograms.program_exact codec scalars D rows Γ (fun _ _ => large) a s z).mpr
    ⟨i,c,included has,id,t,ok,ends⟩

private theorem map_schedule {I J : Type} (next : I → Expr → List Expr) (other : J → Expr → List Expr)
    (f : I → J) (plan : List I) (grow : ∀ i ∈ plan, ∀ x, next i x ⊆ other (f i) x) (x : Expr) :
    follow next plan x ⊆ follow other (plan.map f) x := by
  induction plan generalizing x with
  | nil => exact fun _ h => h
  | cons a rest tail =>
    intro z hit
    obtain ⟨u,first,last⟩ := List.mem_flatMap.mp hit
    exact List.mem_flatMap.mpr ⟨u,grow a (.head _) x first,
      tail (fun i hi => grow i (.tail _ hi)) u last⟩

/-- One common pool of equation instances and one common pool of rewrite
instances. The pair records only the counts of equality firings surrounding
this reaction. -/
def sharedRound (ep : Pool D Γ (equations E)) (rp : Pool D Γ P) (counts : Nat × Nat) : Round D E P Γ :=
  ⟨List.replicate counts.1 ep,rp,List.replicate counts.2 ep⟩

private theorem grow_reaction (r : Round D E P Γ) (ep : Pool D Γ (equations E)) (rp : Pool D Γ P)
    (equationsCovered : ∀ p ∈ r.before ++ r.after, p ⊆ ep) (rewriteCovered : r.rewrite ⊆ rp) (x : Expr) :
    reaction codec scalars D E P Γ r x ⊆ reaction codec scalars D E P Γ
      (sharedRound D E P Γ ep rp (r.before.length,r.after.length)) x := by
  have widen (ps : List (Pool D Γ (equations E))) (sup : ∀ p ∈ ps, p ⊆ ep) (row : Expr) :
      equationPass codec scalars D E Γ ps row ⊆ equationPass codec scalars D E Γ (List.replicate ps.length ep) row := by
    simpa only [List.map_const'] using
      map_schedule (fire codec scalars D Γ (equations E)) (fire codec scalars D Γ (equations E)) (fun _ => ep) ps
        (fun p mem => fire_mono codec scalars D Γ (equations E) (sup p mem)) row
  intro z hit
  obtain ⟨a,pre,tail⟩ := List.mem_flatMap.mp hit
  obtain ⟨b,main,post⟩ := List.mem_flatMap.mp tail
  exact List.mem_flatMap.mpr ⟨a,widen r.before (fun p h => equationsCovered p (List.mem_append_left _ h)) x pre,
    List.mem_flatMap.mpr ⟨b,fire_mono codec scalars D Γ P rewriteCovered a main,
      widen r.after (fun p h => equationsCovered p (List.mem_append_right _ h)) b post⟩⟩

/-- Every finite run works with fixed finite providers throughout. Only the
two equation counts surrounding each reaction are scheduled. Providers are
free to return more candidates, each checked again at the current input. -/
theorem fixed_pools_iff (A : Tm H n) (formed : Formed R Γ A)
    (eg : ∀ e ∈ E, e.Qualified R) (pg : ∀ p ∈ P, p.Qualified R)
    (x y : (object (R := R) E P Γ A).Term) :
    (fiber R {e | e ∈ E} {p | p ∈ P} Γ A).MultiStep x y ↔
      ∃ (ep : Pool D Γ (equations E)) (rp : Pool D Γ P) (counts : List (Nat × Nat)), (wire codec scalars).store (A,y.val) ∈
        itinerary codec scalars D E P Γ (counts.map (sharedRound D E P Γ ep rp))
          ((wire codec scalars).store (A,x.val)) := by
  rw [fiber_reach_iff codec scalars D E P Γ A formed eg pg]
  constructor
  · rintro ⟨rs,hit⟩
    let ep := rs.flatMap fun r => (r.before ++ r.after).flatten
    let rp := rs.flatMap (·.rewrite)
    let counts (r : Round D E P Γ) := (r.before.length,r.after.length)
    refine ⟨ep,rp,rs.map counts,?_⟩
    rw [List.map_map]
    refine map_schedule (reaction codec scalars D E P Γ) (reaction codec scalars D E P Γ)
      (sharedRound D E P Γ ep rp ∘ counts) rs ?_ _ hit
    intro r used row
    apply grow_reaction
    · intro pool present c approved
      exact List.mem_flatMap.mpr ⟨r,used,List.mem_flatten.mpr ⟨pool,present,approved⟩⟩
    · intro c approved; exact List.mem_flatMap.mpr ⟨r,used,approved⟩
  · rintro ⟨ep,rp,counts,ok⟩; exact ⟨_,ok⟩

end General

namespace Example
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId NativeNaturalVectorFamilies
open CorpusSteps.Append (addZero addSucc)
open StructuralTreeFolds (heads scalars)

local instance : DecidableRel Programs.rules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred Programs.rules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (Programs.rules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel Programs.rules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel Programs.rules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

/-- Use the two natural addition rows from IndexedNatVecAppend, assigning
AddZero the role of an equation for this example and AddSucc the role of a reaction. -/
abbrev eqs := [addZero]
abbrev rules := [addSucc]
abbrev ctx : Tower.Ctx 0 := .nil

def redex : Tower.Tm 0 := Programs.add (succApp zeroTm) zeroTm
def start : Tower.Tm 0 := Programs.add zeroTm redex
def contractum : Tower.Tm 0 := succApp (Programs.add zeroTm zeroTm)
def finish : Tower.Tm 0 := Programs.add zeroTm contractum

abbrev natRow (x : Tower.Tm 0) := (wire heads scalars).store (natTm,x)

def offer (rows : List (Schema Tower.Head)) (i : Fin rows.length) (σ : Sub Tower.Head rows[i].arity 0) :=
  (Hosting.propose Programs.decoder rows (Γ := ctx) natTm Programs.choices 48 i σ).toList

def schedule : Round Programs.decoder eqs rules ctx where
  before := [offer (equations eqs) ⟨0,by decide⟩ (fun _ => redex)]
  rewrite := offer rules ⟨0,by decide⟩ (fun _ => zeroTm)
  after := [offer (equations eqs) ⟨1,by decide⟩ (fun _ => contractum)]

private theorem fire_certificates (rows : List (Schema Tower.Head)) (offered : Pool Programs.decoder ctx rows)
    (x y : Tower.Tm 0)
    (ok : (offered.filterMap (Receipts.Instance.endpoints Programs.decoder natTm)).contains (x,y) = true) :
    natRow y ∈ fire heads scalars Programs.decoder ctx rows offered (natRow x) := by
  obtain ⟨c,has,valid⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp ok)
  exact (StructuralConvertedPrograms.program_exact heads scalars Programs.decoder rows ctx (fun _ _ => offered)
    natTm x _).mpr ⟨c.index,c,has,rfl,y,valid,rfl⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem forward_equation : natRow redex ∈ fire heads scalars Programs.decoder ctx (equations eqs)
    (offer (equations eqs) ⟨0,by decide⟩ (fun _ => redex)) (natRow start) :=
  fire_certificates _ _ _ _ (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem rewrite_at_redex : natRow contractum ∈ fire heads scalars Programs.decoder ctx rules schedule.rewrite (natRow redex) :=
  fire_certificates _ _ _ _ (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem reverse_equation : natRow finish ∈ fire heads scalars Programs.decoder ctx (equations eqs)
    (offer (equations eqs) ⟨1,by decide⟩ (fun _ => contractum)) (natRow contractum) :=
  fire_certificates _ _ _ _ (by decide +kernel)

def runExample := reaction heads scalars Programs.decoder eqs rules ctx schedule (natRow start)

def rawExample := fire heads scalars Programs.decoder ctx rules schedule.rewrite (natRow start)

theorem one_reaction : natRow finish ∈ reaction heads scalars Programs.decoder eqs rules ctx schedule (natRow start) := by
  exact List.mem_flatMap.mpr ⟨natRow redex,List.mem_flatMap.mpr ⟨_,forward_equation,.head _⟩,
    List.mem_flatMap.mpr ⟨_,rewrite_at_redex,List.mem_flatMap.mpr ⟨_,reverse_equation,.head _⟩⟩⟩

/-- At the original state, the rewrite inventory alone cannot fire for *any*
pool or output. The first equation is essential to enable this reaction. -/
theorem needs_equation (p : Pool Programs.decoder ctx rules) (out : Expr) :
    out ∉ fire heads scalars Programs.decoder ctx rules p (natRow start) := by
  intro hit
  obtain ⟨_,⟨r,listed,σ,_,lhs,_,_⟩,_⟩ :=
    (fire_iff heads scalars Programs.decoder ctx rules .nil natTm start out).mp ⟨p,hit⟩
  obtain rfl : r = addSucc := List.mem_singleton.mp listed
  have bad : zeroTm = succApp (σ (1 : Fin 2)) := (Tm.app.inj lhs).2
  cases bad

/-- A genuine dependent equation has distinct principal displays on its two
sides. Its separately installed converse changes which display is principal. -/
theorem reversed_dependent_display :
    (converse CorpusSteps.Append.nilRow).Qualified Programs.rules ∧
      (converse CorpusSteps.Append.nilRow).leftType ≠ CorpusSteps.Append.nilRow.leftType :=
  ⟨converse_qualified _ CorpusSteps.Append.nil_qualified,by
    change (CorpusSteps.Append.nilRow.rightType : Tower.Tm 3) ≠ CorpusSteps.Append.nilRow.leftType
    decide +kernel⟩

end Example

end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralModuloPrograms
