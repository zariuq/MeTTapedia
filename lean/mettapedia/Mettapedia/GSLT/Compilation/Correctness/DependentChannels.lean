module

public import Mettapedia.GSLT.Compilation.Correctness.DependentInference
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveTelescopeSpine

/-!
# Reading a dependent judgment as a transition

A channel is a call in the context Γ, x : A, y : A. Every field can
be a dependent expression in the context and the two endpoints.
Substitution at a pair of well-typed states therefore yields a formed
request. The request keeps all its local assumptions in order.

An interpretation carries declarations, scopes and templates. Selecting
a different number of fields is allowed. The proof of naturality at a
use follows from substitution in the call template.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitive (ContextFormation Typing)

variable {n : Nat}

inductive Role
  | equation
  | reduction
  deriving DecidableEq

structure Profile (L : Language) (n : Nat) where
  context : Context n
  sort : Term n
  assumptions : List (Call L.judgments n)
  roles : Role → List (Call L.judgments (n+2))

namespace Profile

variable {L : Language} (p : Profile L n)

abbrev pairContext : Context (n+2) :=
  .snoc (.snoc p.context p.sort) (rename wk p.sort)

def required : List Check :=
  [.scope p.context,.scope p.pairContext] ++
    p.assumptions.flatMap (Call.requirements p.context) ++
    (p.roles .equation ++ p.roles .reduction).flatMap (Call.requirements p.pairContext)

structure WellFormed : Prop where
  context : ContextFormation (rules L.entry) p.context
  extended : ContextFormation (rules L.entry) p.pairContext
  assumptions : ∀ a ∈ p.assumptions, Valid L.entry (a.requirements p.context)
  roles : ∀ r, ∀ a ∈ p.roles r, Valid L.entry (a.requirements p.pairContext)

theorem wellFormed_iff :
    p.WellFormed ↔ ∃ proof, replay L.entry p.required proof := by
  rw [replay_iff]
  have scope (j) (xs : Context j) : Valid L.entry [.scope xs] ↔ ContextFormation (rules L.entry) xs := by
    simp only [Valid,List.mem_singleton,forall_eq]
    exact DependentFormation.answers_iff (P := program L.entry) (.context xs)
  have part {m} (xs : List (Call L.judgments m)) (Γ : Context m) :
      Valid L.entry (xs.flatMap (Call.requirements Γ)) ↔
        ∀ x ∈ xs, Valid L.entry (x.requirements Γ) := by
    simp only [Valid,List.forall_mem_flatMap]
  unfold required
  rw [valid_append,valid_append,part,part,
    show [Check.scope p.context,Check.scope p.pairContext] =
      [Check.scope p.context] ++ [Check.scope p.pairContext] from rfl,valid_append,scope,scope]
  constructor
  · intro h
    exact ⟨⟨⟨h.context,h.extended⟩,h.assumptions⟩,fun a m =>
      (List.mem_append.mp m).elim (h.roles .equation a) (h.roles .reduction a)⟩
  · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩
    refine ⟨a,b,c,?_⟩
    intro role x mem
    cases role with
    | equation => exact d x (List.mem_append_left _ mem)
    | reduction => exact d x (List.mem_append_right _ mem)

end Profile

structure View (n : Nat) where
  base : Stage
  profile : Profile base.language n
  checked : profile.WellFormed

namespace View

variable (A : View n)

abbrev L := A.base.language
abbrev State := {x : Term n // Typing (rules A.L.entry) A.profile.context x A.profile.sort}
abbrev At (k : Role) := Fin (A.profile.roles k).length
abbrev template (k : Role) (i : A.At k) := (A.profile.roles k).get i

def endpoints (x y : A.State) : Assignment (n+2) n := consSub y.val (consSub x.val ids)

theorem typed (x y : A.State) :
    FormationSensitive.CtxMor (rules A.L.entry) A.profile.pairContext A.profile.context (A.endpoints x y) := by
  have same : FormationSensitive.CtxMor (rules A.L.entry) A.profile.context A.profile.context ids := by
    intro i
    simpa [ids] using Typing.var (R := rules A.L.entry) (Γ := A.profile.context) i
  have plus := same.extend (type := A.profile.sort) (term := x.val)
    (by simpa only [subst_ids] using x.property)
  exact plus.extend
    (by simpa only [subst_consSub_rename_wk,subst_ids] using y.property)

def request (k : Role) (i : A.At k) (x y : A.State) : Request A.L.judgments :=
  ⟨n,A.profile.context,A.profile.assumptions,(A.template k i).atSub (A.endpoints x y)⟩

theorem formed (k : Role) (i : A.At k) (x y : A.State) :
    Valid A.L.entry (A.request k i x y).guards := by
  apply valid_append.mpr
  constructor
  · intro q h
    obtain ⟨a,m,yes⟩ := List.mem_flatMap.mp h
    exact A.checked.assumptions a m q yes
  · have template := A.checked.roles k (A.template k i) (List.get_mem _ i)
    obtain ⟨_,fields⟩ := (slots_iff _ _ _ _).mp template
    exact (slots_iff _ _ _ _).mpr ⟨A.checked.context,typedSubstitution fields (A.typed x y)⟩

def query (k : Role) (i : A.At k) (x y : A.State) : Fact A.L :=
  ⟨A.request k i x y,A.formed k i x y⟩

end View

structure ChannelMap (A B : View n) where
  hom : A.base ⟶ B.base
  context : A.profile.context.mapConst hom.val.names = B.profile.context
  sort : A.profile.sort.mapConst hom.val.names = B.profile.sort
  assumptions : A.profile.assumptions.map hom.val.call = B.profile.assumptions
  locate : ∀ k, A.At k → B.At k
  channel : ∀ k i, hom.val.call (A.template k i) = B.template k (locate k i)

namespace ChannelMap

variable {A B C : View n} (f : ChannelMap A B) (g : ChannelMap B C)

def state (x : A.State) : B.State :=
  ⟨x.val.mapConst f.hom.val.names,by
    have mapped := x.property.mapConst f.hom.property.toTyped.constants
    rw [f.context,f.sort] at mapped
    exact mapped⟩

theorem arguments (x y : A.State) :
    f.hom.val.arguments (A.endpoints x y) = B.endpoints (f.state x) (f.state y) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
  · rfl
  · rfl
  · intro j; rfl

theorem query (k : Role) (i : A.At k) (x y : A.State) :
    interpret f.hom (A.query k i x y) =
      B.query k (f.locate k i) (f.state x) (f.state y) := by
  apply Subtype.ext
  change f.hom.val.request (A.request k i x y) =
    B.request k (f.locate k i) (f.state x) (f.state y)
  simp only [Templates.request,View.request,f.context,f.assumptions,Templates.atSub,
    f.channel,f.arguments]

@[ext] theorem ext {f g : ChannelMap A B} (base : f.hom = g.hom) (which : f.locate = g.locate) :
    f = g := by
  cases f
  cases g
  cases base
  cases which
  rfl

def id (A : View n) : ChannelMap A A where
  hom := 𝟙 _
  context := Ctx.mapConst_id _
  sort := Tm.mapConst_id _
  assumptions := by
    change List.map (Templates.identity _).call _ = _
    rw [funext (Templates.identity_call (n := n) (ds := A.L.judgments))]
    exact List.map_id _
  locate _ i := i
  channel _ _ := Templates.identity_call _

def comp : ChannelMap A C where
  hom := f.hom ≫ g.hom
  context := by
    change Ctx.mapConst (fun c => g.hom.val.names (f.hom.val.names c)) _ = _
    rw [← Ctx.mapConst_mapConst,f.context,g.context]
  sort := by
    change Tm.mapConst (fun c => g.hom.val.names (f.hom.val.names c)) _ = _
    rw [← Tm.mapConst_mapConst,f.sort,g.sort]
  assumptions := by
    refine Eq.trans ?_ g.assumptions
    rw [← f.assumptions,List.map_map]
    exact List.map_congr_left (fun x _ => f.hom.val.composite g.hom.val x)
  locate k i := g.locate k (f.locate k i)
  channel k i := by
    change (f.hom.val.thenMap g.hom.val).call _ = _
    rw [Templates.composite,f.channel,g.channel]

@[simp] theorem state_identity (A : View n) (x : A.State) : (id A).state x = x :=
  Subtype.ext (Tm.mapConst_id _)

theorem state_comp (x : A.State) : (f.comp g).state x = g.state (f.state x) :=
  Subtype.ext (Tm.mapConst_mapConst f.hom.val.names g.hom.val.names x.val).symm

end ChannelMap

instance : Category (View n) where
  Hom := ChannelMap
  id := ChannelMap.id
  comp := ChannelMap.comp
  id_comp _ := ChannelMap.ext (Category.id_comp _) rfl
  comp_id _ := ChannelMap.ext (Category.comp_id _) rfl
  assoc _ _ _ := ChannelMap.ext (Category.assoc _ _ _) rfl

def base (n : Nat) : View n ⥤ Stage where
  obj := View.base
  map := ChannelMap.hom
  map_id _ := rfl
  map_comp _ _ := rfl

#print axioms Profile.wellFormed_iff
#print axioms View.formed
#print axioms ChannelMap.query

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public
