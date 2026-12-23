module

public import Mettapedia.GSLT.Compilation.Correctness.Families.RouteQuestions

/-!
# Questions formed from statements with named objects

A question can have parts that were written at several stages. A part is
a statement of its own stage with a name for each of its objects. At a
common stage the parts are joined, where two objects with one name and
one sort are the same object.

An interpretation acts on the parts and on the joined question. The two
results agree when different sorts attached to the same label remain
different. This holds for any action on a frame with unique labels, and
also when the interpretation has a way back for all the parts.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.QuestionContexts

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstantExpansion (expand expandCtx expandCtx_lookup expand_rename)
open IndCompiler.Contextual DependentJudgments
open Receiving (Plan ActionOf)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

variable {A B : Program} (f : ActionOf A B)

/-! ### Contexts with names -/

/-- The names stay as they are and the types are interpreted. -/
abbrev Frame.image (s : Frame) : Frame := ⟨s.size,expandCtx f.val.symbols s.context,s.names⟩

def Placement.image {s t : Frame} (p : Placement s t) : Placement (s.image f) (t.image f) where
  map := p.map
  named := p.named
  typed := fun (j : Fin s.size) => by
    have eq : expand f.val.symbols (t.context.lookup (p.map j)) =
        rename p.map (expand f.val.symbols (s.context.lookup j)) := by rw [p.typed,expand_rename]
    exact (expandCtx_lookup ..).trans (eq.trans (congrArg _ (expandCtx_lookup ..).symm))

def Join.image {s t : Frame} (j : Join s t) : Join (s.image f) (t.image f) :=
  ⟨j.frame.image f,j.left.image f,j.right.image f⟩

/-- One more object in the common context. -/
def Join.grow {s t : Frame} (j : Join t s) (a : Term s.size) (x : Label) (b : Term j.frame.size)
    (placed : b = rename j.right.map a) : Join t (s.snoc a x) :=
  ⟨j.frame.snoc b x,j.left.compose (.prior j.frame b x),
    (j.right.compose (.prior j.frame b x)).extend a x (0 : Fin (j.frame.size+1)) rfl (by
      subst placed
      change rename wk (rename j.right.map a) = _
      rw [rename_comp]; rfl)⟩

/-- The object is already there. -/
theorem append_old {s t : Frame} {a : Term s.size} {x : Label} {j : Join t s}
    {i : Fin j.frame.size} (found : (List.finRange j.frame.size).find? (fun i =>
      decide (j.frame.names i = x ∧ j.frame.context.lookup i = rename j.right.map a)) = some i) :
    ∃ (named : j.frame.names i = x) (fit : j.frame.context.lookup i = rename j.right.map a),
      append s a x j = .ok ⟨j.frame,j.left,j.right.extend a x i named fit⟩ := by
  have selected := List.find?_some found
  have yes := of_decide_eq_true selected
  refine ⟨yes.1,yes.2,?_⟩
  unfold append
  dsimp only
  split
  · rename_i i' found'
    cases Option.some.inj (found.symm.trans found')
    rfl
  · rename_i none
    cases found.symm.trans none

/-- The object is new. A slot of the caller has only one type. -/
theorem append_new {s t : Frame} {a : Term s.size} {x : Label} {j : Join t s}
    (none : (List.finRange j.frame.size).find? (fun i =>
      decide (j.frame.names i = x ∧ j.frame.context.lookup i = rename j.right.map a)) = none)
    {v : Join t (s.snoc a x)} :
    append s a x j = .ok v ↔ v = j.grow a x _ rfl ∧ ∀ name, x = .caller name →
      (List.finRange j.frame.size).any (fun i => decide (j.frame.names i = x)) = false := by
  unfold append
  dsimp only
  split
  · rename_i i found
    cases none.symm.trans found
  · cases x with
    | rigid name =>
      refine ⟨fun ok => ⟨(Except.ok.inj ok).symm,nofun⟩,?_⟩
      rintro ⟨rfl,_⟩
      rfl
    | caller name =>
      cases seen : (List.finRange j.frame.size).any (fun i =>
        decide (j.frame.names i = Label.caller name)) with
      | true =>
        refine ⟨fun ok => ?_,fun free => absurd (free.2 name rfl) (by simp)⟩
        contradiction
      | false =>
        refine ⟨fun ok => ⟨(Except.ok.inj ok).symm,fun _ _ => rfl⟩,?_⟩
        rintro ⟨rfl,_⟩
        rfl

variable {f}

/-- The second interpretation takes every type of the context back. -/
def Returned (f : ActionOf A B) (g : ActionOf B A) {n : Nat} (Γ : Context n) : Prop :=
  expandCtx g.val.symbols (expandCtx f.val.symbols Γ) = Γ

variable {g : ActionOf B A}

theorem Returned.lookup {n : Nat} {Γ : Context n} (h : Returned f g Γ) (i : Fin n) :
    expand g.val.symbols (expand f.val.symbols (Γ.lookup i)) = Γ.lookup i := by
  rw [← expandCtx_lookup,← expandCtx_lookup,h]

theorem Returned.snoc_iff {n : Nat} {Γ : Context n} {a : Term n} :
    Returned f g (Γ.snoc a) ↔
      Returned f g Γ ∧ expand g.val.symbols (expand f.val.symbols a) = a := by
  unfold Returned
  simp only [expandCtx,Ctx.snoc.injEq]

private theorem rename_wk_injective {n : Nat} :
    Function.Injective (rename wk : Term n → Term (n+1)) := by
  intro a b eq
  simpa only [inst0_rename_wk] using congrArg (inst0 a) eq

def Frame.uniqueNames (s : Frame) : Bool :=
  decide ((List.finRange s.size).map s.names).Nodup

theorem Frame.uniqueNames_iff {s : Frame} :
    s.uniqueNames = true ↔ Function.Injective s.names := by
  unfold Frame.uniqueNames
  rw [decide_eq_true_iff, List.nodup_map_iff_inj_on (List.nodup_finRange s.size)]
  constructor
  · intro hinj i j h
    exact hinj i (List.mem_finRange i) j (List.mem_finRange j) h
  · intro hinj i _ j _ h
    exact hinj h

/-- A map can merge arbitrarily many sorts. Only two slots that
share a label need to retain their distinction in this frame. -/
def Frame.KeepsApart (f : ActionOf A B) (s : Frame) : Prop :=
  ∀ i j : Fin s.size, s.names i = s.names j →
    expand f.val.symbols (s.context.lookup i) = expand f.val.symbols (s.context.lookup j) →
    s.context.lookup i = s.context.lookup j

theorem Frame.KeepsApart.of_injective {f : ActionOf A B} {s : Frame}
    (hinj : Function.Injective s.names) : s.KeepsApart f :=
  fun _ _ h _ => congrArg s.context.lookup (hinj h)

theorem Frame.KeepsApart.of_returned {f : ActionOf A B} {g : ActionOf B A} {s : Frame}
    (hret : Returned f g s.context) : s.KeepsApart f := by
  intro i j _ heq
  rw [← hret.lookup i, ← hret.lookup j, heq]

theorem Frame.KeepsApart.of_snoc {f : ActionOf A B} {s : Frame} {b : Term s.size} {x : Label}
    (h : (s.snoc b x).KeepsApart f) : s.KeepsApart f := by
  intro i j hname heq
  have h1 : (s.snoc b x).names i.succ = (s.snoc b x).names j.succ := hname
  have h2 : expand f.val.symbols ((s.snoc b x).context.lookup i.succ) =
      expand f.val.symbols ((s.snoc b x).context.lookup j.succ) := by
    simp only [Frame.snoc, Ctx.lookup_snoc_succ, expand_rename, heq]
  have h3 := h i.succ j.succ h1 h2
  simp only [Frame.snoc, Ctx.lookup_snoc_succ] at h3
  exact rename_wk_injective h3

theorem relabel_image {s t u : Frame} (same : s = u) (j : Join t s) :
    (same ▸ j : Join t u).image f = (congrArg (Frame.image f) same) ▸ j.image f := by
  cases same
  rfl

theorem append_image_of_keepsApart {f : ActionOf A B} {s t : Frame} {a : Term s.size} {x : Label}
    {j : Join t s} {v : Join t (s.snoc a x)}
    (apart : v.frame.KeepsApart f) (ok : append s a x j = .ok v) :
    j.frame.KeepsApart f ∧
      append (s.image f) (expand f.val.symbols a) x (j.image f) = .ok (v.image f) := by
  have reflects : j.frame.KeepsApart f ∧ ∀ k, j.frame.names k = x →
      expand f.val.symbols (j.frame.context.lookup k) =
        expand f.val.symbols (rename j.right.map a) →
      j.frame.context.lookup k = rename j.right.map a := by
    cases found : (List.finRange j.frame.size).find? (fun i =>
        decide (j.frame.names i = x ∧ j.frame.context.lookup i = rename j.right.map a)) with
    | some i =>
      obtain ⟨named, fit, eq⟩ := append_old found
      cases Except.ok.inj (eq.symm.trans ok)
      refine ⟨apart,?_⟩
      intro k hk same
      have hki : expand f.val.symbols (j.frame.context.lookup k) =
          expand f.val.symbols (j.frame.context.lookup i) := by rw [same,fit]
      exact (apart k i (hk.trans named.symm) hki).trans fit
    | none =>
      obtain ⟨rfl,_⟩ := (append_new found).mp ok
      refine ⟨apart.of_snoc,?_⟩
      intro k hk same
      have hname : (j.frame.snoc (rename j.right.map a) x).names k.succ =
          (j.frame.snoc (rename j.right.map a) x).names (0 : Fin (j.frame.size + 1)) := hk
      have heq : expand f.val.symbols ((j.frame.snoc (rename j.right.map a) x).context.lookup k.succ) =
          expand f.val.symbols ((j.frame.snoc (rename j.right.map a) x).context.lookup (0 : Fin (j.frame.size + 1))) := by
        simp only [Frame.snoc, Ctx.lookup_snoc_succ, Ctx.lookup_snoc_zero, expand_rename, same]
      have h3 := apart k.succ (0 : Fin (j.frame.size + 1)) hname heq
      simp only [Join.grow, Frame.snoc, Ctx.lookup_snoc_succ, Ctx.lookup_snoc_zero] at h3
      exact rename_wk_injective h3
  have alike : (fun i : Fin j.frame.size => decide (j.frame.names i = x ∧
        (expandCtx f.val.symbols j.frame.context).lookup i =
          rename j.right.map (expand f.val.symbols a))) =
      fun i : Fin j.frame.size => decide (j.frame.names i = x ∧
        j.frame.context.lookup i = rename j.right.map a) := by
    funext i
    refine decide_eq_decide.mpr (and_congr_right fun hx => ?_)
    rw [expandCtx_lookup,← expand_rename]
    refine ⟨fun same => ?_,fun same => by rw [same]⟩
    exact reflects.2 i hx same
  cases found : (List.finRange j.frame.size).find? (fun i =>
      decide (j.frame.names i = x ∧ j.frame.context.lookup i = rename j.right.map a)) with
  | some i =>
    obtain ⟨named,fit,eq⟩ := append_old found
    cases Except.ok.inj (eq.symm.trans ok)
    rw [← alike] at found
    obtain ⟨_,_,eq⟩ := @append_old (s.image f) (t.image f) (expand f.val.symbols a) x (j.image f)
      i found
    exact ⟨reflects.1,eq⟩
  | none =>
    obtain ⟨rfl,free⟩ := (append_new found).mp ok
    refine ⟨reflects.1,?_⟩
    rw [← alike] at found
    refine (@append_new (s.image f) (t.image f) (expand f.val.symbols a) x (j.image f)
      found _).mpr ⟨?_,free⟩
    have grown : ∀ (b c : Term j.frame.size)
        (hb : b = rename j.right.map (expand f.val.symbols a))
        (hc : c = rename j.right.map (expand f.val.symbols a)),
        (j.image f).grow (expand f.val.symbols a) x b hb =
          (j.image f).grow (expand f.val.symbols a) x c hc := by
      intro b c hb hc
      cases hb.trans hc.symm
      rfl
    exact grown (expand f.val.symbols (rename j.right.map a)) _ (expand_rename ..) rfl

theorem append_image {s t : Frame} {a : Term s.size} {x : Label} {j : Join t s}
    {v : Join t (s.snoc a x)} (here : Returned f g j.frame.context)
    (new : expand g.val.symbols (expand f.val.symbols a) = a) (ok : append s a x j = .ok v) :
    Returned f g v.frame.context ∧
      append (s.image f) (expand f.val.symbols a) x (j.image f) = .ok (v.image f) := by
  have back : expand g.val.symbols (expand f.val.symbols (rename j.right.map a)) =
      rename j.right.map a := by rw [expand_rename,expand_rename,new]
  have returned : Returned f g v.frame.context := by
    cases found : (List.finRange j.frame.size).find? (fun i =>
        decide (j.frame.names i = x ∧ j.frame.context.lookup i = rename j.right.map a)) with
    | some i =>
      obtain ⟨_,_,eq⟩ := append_old found
      cases Except.ok.inj (eq.symm.trans ok)
      exact here
    | none =>
      obtain ⟨rfl,_⟩ := (append_new found).mp ok
      exact Returned.snoc_iff.mpr ⟨here,back⟩
  exact ⟨returned,(append_image_of_keepsApart (.of_returned returned) ok).2⟩

theorem joinInto_image_of_keepsApart {f : ActionOf A B} {t : Frame} {n : Nat} (Γ : Context n) :
    ∀ (xs : Fin n → Label) {v : Join t ⟨n, Γ, xs⟩},
      v.frame.KeepsApart f → joinInto t Γ xs = .ok v →
      t.KeepsApart f ∧ joinInto (t.image f) (expandCtx f.val.symbols Γ) xs = .ok (v.image f) := by
  induction Γ with
  | nil =>
    intro xs v apart ok
    cases ok
    refine ⟨apart, ?_⟩
    change Except.ok _ = _
    refine congrArg Except.ok ?_
    unfold Join.image Placement.image Placement.identity
    congr
  | snoc Γ a ih =>
    intro xs v apart ok
    rw [joinInto] at ok
    obtain ⟨j, read, ok⟩ := bind_ok ok
    obtain ⟨joined, extended, ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    have keep : ∀ {u : Frame} (same : Frame.snoc ⟨_, Γ, fun i => xs i.succ⟩ a (xs 0) = u),
        (same ▸ joined : Join t u).frame.KeepsApart f → joined.frame.KeepsApart f := by
      rintro u rfl h
      exact h
    obtain ⟨hmid, second⟩ := append_image_of_keepsApart (keep _ apart) extended
    obtain ⟨hstart, first⟩ := ih (fun i => xs i.succ) hmid read
    refine ⟨hstart, ?_⟩
    rw [relabel_image]
    change joinInto (t.image f) ((expandCtx f.val.symbols Γ).snoc (expand f.val.symbols a)) xs = _
    rw [joinInto]
    simp only [bind, Except.bind, first]
    erw [second]
    rfl

theorem join_image_of_keepsApart {f : ActionOf A B} {s t : Frame} {v : Join s t}
    (apart : v.frame.KeepsApart f) (ok : join s t = .ok v) :
    s.KeepsApart f ∧ join (s.image f) (t.image f) = .ok (v.image f) :=
  joinInto_image_of_keepsApart t.context t.names apart ok

theorem join_image_of_injective {f : ActionOf A B} {s t : Frame} {v : Join s t}
    (hinj : Function.Injective v.frame.names) (ok : join s t = .ok v) :
    join (s.image f) (t.image f) = .ok (v.image f) :=
  (join_image_of_keepsApart (.of_injective hinj) ok).2

private theorem joinInto_returned {t : Frame} (start : Returned f g t.context) {n : Nat} (Γ : Context n) :
    ∀ (xs : Fin n → Label), Returned f g Γ → ∀ {v : Join t ⟨n,Γ,xs⟩}, joinInto t Γ xs = .ok v →
      Returned f g v.frame.context := by
  induction Γ with
  | nil =>
    intro xs _ v ok
    cases ok
    exact start
  | snoc Γ a ih =>
    intro xs both v ok
    obtain ⟨before,new⟩ := Returned.snoc_iff.mp both
    rw [joinInto] at ok
    obtain ⟨j,read,ok⟩ := bind_ok ok
    obtain ⟨joined,extended,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    have last := (append_image (ih (fun i => xs i.succ) before read) new extended).1
    have keep : ∀ {u : Frame} (same : Frame.snoc ⟨_,Γ,fun i => xs i.succ⟩ a (xs 0) = u),
        Returned f g (same ▸ joined : Join t u).frame.context := by
      rintro u rfl
      exact last
    exact keep _

theorem joinInto_image {t : Frame} (start : Returned f g t.context) {n : Nat} (Γ : Context n) :
    ∀ (xs : Fin n → Label), Returned f g Γ → ∀ {v : Join t ⟨n,Γ,xs⟩}, joinInto t Γ xs = .ok v →
      Returned f g v.frame.context ∧
        joinInto (t.image f) (expandCtx f.val.symbols Γ) xs = .ok (v.image f) := by
  intro xs valid v ok
  have keep := joinInto_returned start Γ xs valid ok
  exact ⟨keep,(joinInto_image_of_keepsApart Γ xs (.of_returned keep) ok).2⟩

theorem join_image {s t : Frame} (left : Returned f g s.context) (right : Returned f g t.context)
    {v : Join s t} (ok : join s t = .ok v) :
    Returned f g v.frame.context ∧ join (s.image f) (t.image f) = .ok (v.image f) :=
  joinInto_image left t.context t.names right ok

/-! ### Statements and the question they form -/

/-- A statement of one language with a name for each of its objects. -/
structure Statement (P : Program) where
  claim : P.Claim
  tags : List Label
  measured : tags.length = claim.val.depth

theorem Statement.ext {P : Program} {x y : Statement P} (claim : x.claim = y.claim)
    (tags : x.tags = y.tags) : x = y := by
  cases x
  cases y
  cases claim
  cases tags
  rfl

abbrev Statement.frame {P : Program} (x : Statement P) : Frame :=
  ⟨x.claim.val.depth,x.claim.val.context,fun j => x.tags.get (j.cast x.measured.symm)⟩

/-- An interpretation keeps the names of the objects. -/
def Statement.image (f : ActionOf A B) (x : Statement A) : Statement B :=
  ⟨f.claim x.claim,x.tags,x.measured⟩

/-- The goals of all parts, moved to their common context. -/
def gathered {P : Program} : List (Statement P) →
    Decode (Σ s : Frame, List (Motion.Goal P.root.judgments s.size))
  | [] => .ok ⟨.empty,[]⟩
  | x :: xs => do
    let v ← gathered xs
    let j ← join v.1 x.frame
    return ⟨j.frame,x.claim.val.goal.atSub (renSub j.right.map) ::
      v.2.map (Motion.Goal.atSub (renSub j.left.map))⟩

/-- The question formed from its parts. Two ends give the path from the
first to the second. Judgments give the first one, with the others as
its hypotheses. -/
inductive Combined {P : Program} : List (Statement P) → Motion.Query P.root → Prop
  | path {x y : Statement P} {s : Frame} {l u w r : Motion.Endpoint s.size}
      (ok : gathered [x,y] = .ok ⟨s,[.path l u,.path w r]⟩) :
      Combined [x,y] ⟨_,s.context,[],.path l r⟩
  | judgment {x : Statement P} {xs : List (Statement P)} {s : Frame}
      {c : Call P.root.judgments s.size} {hs : List (Call P.root.judgments s.size)}
      (ok : gathered (x :: xs) = .ok ⟨s,.judgment c :: hs.map .judgment⟩) :
      Combined (x :: xs) ⟨_,s.context,hs,.judgment c⟩

private theorem judgment_injective {ds : DependentJudgments.Signature} {n : Nat} :
    Function.Injective (Motion.Goal.judgment (ds := ds) (n := n)) :=
  fun _ _ same => by cases same; rfl

/-- The parts determine the question. -/
theorem Combined.unique{P : Program} {ps : List (Statement P)} {q q' : Motion.Query P.root}
    (one : Combined ps q) (two : Combined ps q') : q = q' := by
  cases one with
  | path ok =>
    cases two with
    | path ok' =>
      cases Except.ok.inj (ok.symm.trans ok')
      rfl
    | judgment ok' => cases Except.ok.inj (ok.symm.trans ok')
  | judgment ok =>
    cases two with
    | path ok' => cases Except.ok.inj (ok.symm.trans ok')
    | @judgment _ _ s' c' hs' ok' =>
      obtain ⟨rfl,eq⟩ := Sigma.mk.inj (Except.ok.inj (ok.symm.trans ok'))
      obtain ⟨first,rest⟩ := List.cons.inj (eq_of_heq eq)
      cases first
      cases List.map_injective_iff.mpr judgment_injective rest
      rfl

theorem Returned.of_claim {q : A.Claim} (back : g.claim (f.claim q) = q) :
    Returned f g q.val.context := by
  have eq := congrArg Subtype.val back
  rcases q with ⟨⟨n,Γ,hs,goal⟩,typed⟩
  change Motion.Sequent.mk n (expandCtx g.val.symbols (expandCtx f.val.symbols Γ)) _ _ =
    Motion.Sequent.mk n Γ hs goal at eq
  exact eq_of_heq (Motion.Sequent.mk.inj eq).2.1

theorem gathered_image_of_keepsApart {f : ActionOf A B} {ps : List (Statement A)}
    {v : Σ s : Frame, List (Motion.Goal A.root.judgments s.size)}
    (apart : v.1.KeepsApart f) (ok : gathered ps = .ok v) :
    gathered (ps.map (Statement.image f)) = .ok ⟨v.1.image f, v.2.map f.val.goal⟩ := by
  induction ps generalizing v with
  | nil =>
    cases ok
    rfl
  | cons x xs ih =>
    obtain ⟨tail, read, ok⟩ := bind_ok ok
    obtain ⟨j, joined, ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    obtain ⟨htail, second⟩ := join_image_of_keepsApart apart joined
    have first := ih htail read
    simp only [List.map_cons, gathered, bind, Except.bind, first]
    erw [second]
    refine congrArg Except.ok (congrArg (Sigma.mk (j.frame.image f)) ?_)
    refine congrArg₂ List.cons
      (f.val.goal_subst (renSub j.right.map) x.claim.val.goal).symm ?_
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun goal _ => (f.val.goal_subst (renSub j.left.map) goal).symm

private theorem gathered_returned {ps : List (Statement A)}
    (back : ∀ x ∈ ps, g.claim (f.claim x.claim) = x.claim)
    {v : Σ s : Frame, List (Motion.Goal A.root.judgments s.size)} (ok : gathered ps = .ok v) :
    Returned f g v.1.context := by
  induction ps generalizing v with
  | nil =>
    cases ok
    rfl
  | cons x xs ih =>
    obtain ⟨tail,read,ok⟩ := bind_ok ok
    obtain ⟨j,joined,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    have here := ih (fun y mem => back y (List.mem_cons_of_mem _ mem)) read
    exact (join_image here
      (Returned.of_claim (back x List.mem_cons_self)) joined).1

theorem gathered_image {ps : List (Statement A)}
    (back : ∀ x ∈ ps, g.claim (f.claim x.claim) = x.claim)
    {v : Σ s : Frame, List (Motion.Goal A.root.judgments s.size)} (ok : gathered ps = .ok v) :
    Returned f g v.1.context ∧
      gathered (ps.map (Statement.image f)) = .ok ⟨v.1.image f,v.2.map f.val.goal⟩ := by
  have returned := gathered_returned back ok
  exact ⟨returned,gathered_image_of_keepsApart (.of_returned returned) ok⟩

theorem Combined.image_of_keepsApart {ps : List (Statement A)} {q : Motion.Query A.root}
    (formed : Combined ps q) (apart : ∀ v, gathered ps = .ok v → v.1.KeepsApart f) :
    Combined (ps.map (Statement.image f)) (f.val.sequent q) := by
  cases formed with
  | path ok => exact .path (gathered_image_of_keepsApart (apart _ ok) ok)
  | @judgment x xs s c hs ok =>
    have calls : (hs.map Motion.Goal.judgment).map f.val.goal =
        (hs.map f.val.call).map Motion.Goal.judgment := by
      rw [List.map_map,List.map_map]
      rfl
    have moved := (gathered_image_of_keepsApart (apart _ ok) ok)
    simp only [List.map_cons,calls] at moved
    exact @Combined.judgment B (x.image f) (xs.map (Statement.image f)) (s.image f)
      (f.val.call c) (hs.map f.val.call) moved

/-- Returning every part is sufficient to preserve the joint question. -/
theorem Combined.image {ps : List (Statement A)} {q : Motion.Query A.root}
    (back : ∀ x ∈ ps, g.claim (f.claim x.claim) = x.claim) (formed : Combined ps q) :
    Combined (ps.map (Statement.image f)) (f.val.sequent q) := by
  exact formed.image_of_keepsApart fun _ ok => .of_returned (gathered_returned back ok)

#print axioms Combined.image_of_keepsApart
#print axioms Combined.unique
#print axioms Combined.image

end Mettapedia.GSLT.FamilyInterpretation.QuestionContexts

namespace Mettapedia.GSLT.FamilyInterpretation.TypedDiagram

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open IndCompiler.Contextual DependentJudgments
open Receiving (Plan)
open SortReadback (bind_ok)
open QuestionContexts (Statement gathered Combined)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} {D : TypedDiagram r lookup plan}

/-- A part of a question as it was read at its own stage. -/
def Arrival.statement (a : D.Arrival) : Statement a.visit.input.program :=
  ⟨a.original,a.tags,a.measured⟩

/-- The same part at the common stage. -/
def Arrival.moved (a : D.Arrival) : Statement D.receiver.program :=
  a.statement.image a.visit.via.action

namespace Assembly

theorem collect_gathered {xs : List D.Arrival} {b : D.Assembly} (ok : collect xs = .ok b) :
    gathered (xs.map Arrival.moved) = .ok ⟨b.frame,b.parts.map Positioned.goal⟩ := by
  induction xs generalizing b with
  | nil => cases ok; rfl
  | cons a xs ih =>
    obtain ⟨tail,read,ok⟩ := bind_ok ok
    obtain ⟨j,joined,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    simp only [List.map_cons,gathered,bind,Except.bind,ih read]
    erw [joined]
    refine congrArg Except.ok (congrArg (Sigma.mk j.frame) (congrArg (List.cons _) ?_))
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x _ => (x.actual j.left).symm

theorem goal_of_call {s : QuestionContexts.Frame} {x : D.Positioned s}
    {c : Call D.receiver.program.root.judgments s.size} (ok : asCall x = .ok c) :
    x.goal = .judgment c := by
  unfold asCall at ok
  split at ok <;> try contradiction
  cases Except.ok.inj ok
  assumption

/-- The received question is formed from the images of its parts. -/
theorem combined {input : InquiryForm} {xs : List D.Arrival} {b : D.Assembly}
    {q : Motion.Query D.receiver.program.root} (ok : collect xs = .ok b)
    (done : input.combine b = .ok q) : Combined (xs.map Arrival.moved) q := by
  have order := Assembly.order ok
  have goals := collect_gathered ok
  cases input with
  | between =>
    obtain ⟨x,y,l,s,u,w,parts,left,right,rfl⟩ := endpoints done
    rw [parts] at order goals
    subst order
    simp only [List.map_cons,List.map_nil,left,right] at goals ⊢
    exact .path goals
  | judgment =>
    obtain ⟨x,facts,hs,c,parts,every,last,rfl⟩ := judgment_order done
    rw [parts] at order goals
    subst order
    have calls : facts.map Positioned.goal = hs.map Motion.Goal.judgment := by
      clear parts goals done ok
      induction every with
      | nil => rfl
      | cons h _ ih => rw [List.map_cons,List.map_cons,goal_of_call h,ih]
    simp only [List.map_cons,goal_of_call last,calls] at goals ⊢
    exact .judgment goals

end Assembly

#print axioms Assembly.combined

end Mettapedia.GSLT.FamilyInterpretation.TypedDiagram
