module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortEquationPlans
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPartWaiting

/-! # Exact joint possibility, including paths blocked at live unknowns
This is an existential ask in the free first-order term model. It neither
chooses a constructor for the program nor adds equations to the world.
Completeness of a negative answer requires constructor coverage. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPortPossibility
open Mettapedia.Logic.LP ConjunctiveUnification PrincipalPart JointPartRequests SharedPortSkeleton PortEquationPlans
variable {σ : LPSignature} {O : Type}

def possible (w : World σ O) (k : Knowledge σ) (qs : List (Request σ O)) :=
  ∃ δ, Unifies δ k ∧ JointPartWaiting.Satisfies w qs δ

def listed (fs : Addr O → List σ.functionSymbols) (w : World σ O) (δ : Subst σ) (qs : List (Request σ O)) :=
  ∀ e ∈ edges qs, ∃ f ∈ fs e.1, ∃ args, lookup w δ e.1 = some (.app f args)

theorem parent_of_satisfied {w : World σ O} {δ : Subst σ} {qs : List (Request σ O)}
    (sat : JointPartWaiting.Satisfies w qs δ) {e} (atEdge : e ∈ edges qs) :
    ∃ f args, lookup w δ e.1 = some (.app f args) ∧ e.2 < σ.functionArity f := by
  obtain ⟨q,hq,need⟩ := List.mem_flatMap.mp atEdge
  obtain ⟨t,here,hit⟩ := sat q hq
  exact traversed w δ (q.occurrence,[]) q.path (by simp [lookup,here,walk])
    ((walk_hit ..).mpr hit) need

theorem covered {fs : Addr O → List σ.functionSymbols} (all : ∀ a f, f ∈ fs a) {w : World σ O}
    {δ : Subst σ} {qs : List (Request σ O)} (sat : JointPartWaiting.Satisfies w qs δ) :
    listed fs w δ qs := by
  intro e mem
  obtain ⟨f,args,h,_⟩ := parent_of_satisfied sat mem
  exact ⟨f,all e.1 f,args,h⟩

def pack (δ : Subst σ) (val : Addr O → Term σ) : Subst (Sig σ O) :=
  Sum.elim (fun v => lift (δ v)) (fun a => lift (val a))

theorem pack_lift (δ : Subst σ) (val : Addr O → Term σ) (t : Term σ) :
    (pack δ val).applyTerm (lift t) = lift (δ.applyTerm t) := by
  induction t with
  | var | const => rfl
  | app f args ih =>
    change @Term.app (Sig σ O) f _ = @Term.app (Sig σ O) f _
    congr 1; funext j; exact ih j

/-- Only leftover auxiliary variables are forgotten. An existing source
term suffices as filler, even in a signature with no ground inhabitants. -/
def strip (filler : Term σ) : Term (Sig σ O) → Term σ
  | .var (.inl v) => .var v
  | .var (.inr _) => filler
  | .const c => .const c
  | .app f args => .app f (fun j => strip filler (args j))

def unpack (filler : Term σ) (μ : Subst (Sig σ O)) : Subst σ := fun v => strip filler (μ (.inl v))

theorem strip_lift (filler : Term σ) (μ : Subst (Sig σ O)) (t : Term σ) :
    strip filler (μ.applyTerm (lift t)) = (unpack filler μ).applyTerm t := by
  induction t with
  | var | const => rfl
  | app f args ih => change Term.app f _ = Term.app f _; congr 1; funext j; exact ih j

def base (w : World σ O) (k : Knowledge σ) (qs : List (Request σ O)) :=
  lifted k ++ qs.flatMap (endpoints w)

private theorem extend_model [DecidableEq O] (fs : Addr O → List σ.functionSymbols) (filler : Term σ)
    (w : World σ O) (k : Knowledge σ) (qs : List (Request σ O)) (δ : Subst σ)
    (model : Unifies δ k) (sat : JointPartWaiting.Satisfies w qs δ) (catalogue : listed fs w δ qs) :
    ∃ es ∈ branches fs (edges qs), ∃ μ, Unifies μ (base w k qs ++ es) := by
  let val := fun a => (lookup w δ a).getD filler
  let μ := pack δ val
  have live : ∀ q ∈ qs, (w q.occurrence).isSome = true := by
    intro q h; obtain ⟨_,here,_⟩ := sat q h; simp [here]
  have first : Unifies μ (base w k qs) := by
    apply (base_models w qs k μ live).mpr
    constructor
    · intro e mem; simp only [μ,pack_lift,model e mem]
    · intro q h
      obtain ⟨t,here,hit⟩ := sat q h
      have got := (walk_hit ..).mpr hit
      refine ⟨t,here,?_,?_⟩
      · change lift (val (q.occurrence,[])) = (pack δ val).applyTerm (lift t)
        rw [pack_lift]; simp [val,lookup,here,walk]
      · change lift (val (q.occurrence,q.path)) = (pack δ val).applyTerm (lift q.wanted)
        rw [pack_lift]; simp [val,lookup,here,got]
  have second : ∃ es ∈ branches fs (edges qs), Unifies μ es := by
    apply (branch_models fs (edges qs) μ).mpr
    intro a needed
    obtain ⟨⟨b,i⟩,atEdge,same⟩ := List.mem_map.mp (List.mem_dedup.mp needed)
    change b = a at same; subst b
    obtain ⟨f,found,args,here⟩ := catalogue (a,i) atEdge
    refine ⟨f,found,?_,?_⟩
    · intro j h
      obtain ⟨g,vs,also,bound⟩ := parent_of_satisfied sat h
      rw [here] at also
      cases Option.some.inj also
      exact bound
    · have kids (j : Fin (σ.functionArity f)) : val (child a j.val) = args j := by
        simp [val,lookup_child,here,atPort,j.isLt]
      change lift (val a) = .app f (fun j => lift (val (child a j.val)))
      rw [show val a = .app f args by simp [val,here]]
      change @Term.app (Sig σ O) f _ = @Term.app (Sig σ O) f _
      congr 1; funext j; rw [kids j]; rfl
  obtain ⟨es,branch,extra⟩ := second
  exact ⟨es,branch,μ,unifies_append.mpr ⟨first,extra⟩⟩

private theorem recover [DecidableEq O] (fs : Addr O → List σ.functionSymbols) (filler : Term σ)
    (w : World σ O) (k : Knowledge σ) (qs : List (Request σ O))
    (live : ∀ q ∈ qs, (w q.occurrence).isSome = true)
    {es} (branch : es ∈ branches fs (edges qs)) {μ : Subst (Sig σ O)}
    (solved : Unifies μ (base w k qs ++ es)) :
    ∃ δ, Unifies δ k ∧ JointPartWaiting.Satisfies w qs δ ∧ listed fs w δ qs := by
  obtain ⟨first,extra⟩ := unifies_append.mp solved
  obtain ⟨old,ends⟩ := (base_models w qs k μ live).mp first
  have skeleton := (branch_models fs (edges qs) μ).mp ⟨es,branch,extra⟩
  let val := fun a => strip filler (μ (.inr a))
  have connected (e : Edge O) (mem : e ∈ edges qs) :
      atPort (val e.1) e.2 = some (val (child e.1 e.2)) := by
    obtain ⟨f,_,fit,shape⟩ := skeleton e.1 (parent_mem mem)
    simp [val,shape,strip,atPort,fit e.2 mem]
  refine ⟨unpack filler μ,?_,?_,?_⟩
  · intro e h; simpa only [strip_lift] using congrArg (strip filler) (old e h)
  · intro q h
    obtain ⟨t,here,root,leaf⟩ := ends q h
    have read := read_path val (q.occurrence,[]) q.path
      (fun e need => connected e (List.mem_flatMap.mpr ⟨q,h,need⟩))
    have src := congrArg (strip filler) root
    have dst := congrArg (strip filler) leaf
    simp only [strip_lift] at src dst
    refine ⟨t,here,(walk_hit ..).mp ?_⟩
    change walk (strip filler (μ (.inr (q.occurrence,[])))) q.path =
      some (strip filler (μ (.inr (q.occurrence,q.path)))) at read
    simpa only [src,dst] using read
  · intro e mem
    obtain ⟨q,h,need⟩ := List.mem_flatMap.mp mem
    obtain ⟨t,here,root,_⟩ := ends q h
    have start : lookup w (unpack filler μ) (q.occurrence,[]) = some (val (q.occurrence,[])) := by
      have eq := congrArg (strip filler) root
      simp only [strip_lift] at eq
      simp [lookup,here,walk,val,eq]
    have atParent := parent_lookup w (unpack filler μ) val (q.occurrence,[]) q.path start
      (fun n m => connected n (List.mem_flatMap.mpr ⟨q,h,m⟩)) need
    obtain ⟨f,inside,_,shape⟩ := skeleton e.1 (parent_mem mem)
    exact ⟨f,inside,fun j => val (child e.1 j.val),by simpa [val,shape,strip] using atParent⟩

variable [DecidableEq O] [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem succeeds {s : LPSignature} [DecidableEq s.vars] [DecidableEq s.constants]
    [DecidableEq s.functionSymbols] (k : Knowledge s) :
    (unifyTotalStructural k).isSome = true ↔ ∃ δ, Unifies δ k := by
  rw [← Option.ne_none_iff_isSome,unifyTotalStructural_eq_unifyTotal]
  exact (not_congr unifyTotal_eq_none_iff).trans Classical.not_not

def check (fs : Addr O → List σ.functionSymbols) (w : World σ O) (k : Knowledge σ)
    (qs : List (Request σ O)) : Bool :=
  if qs.isEmpty then (unifyTotalStructural k).isSome else
    qs.all (fun q => (w q.occurrence).isSome) &&
    (branches fs (edges qs)).any fun es => (unifyTotalStructural (base w k qs ++ es)).isSome

theorem sound_on (fs : Addr O → List σ.functionSymbols) (w : World σ O) (k : Knowledge σ)
    (qs : List (Request σ O)) (yes : check fs w k qs = true) :
    ∃ δ, Unifies δ k ∧ JointPartWaiting.Satisfies w qs δ ∧ listed fs w δ qs := by
  cases qs with
  | nil =>
    obtain ⟨δ,model⟩ := (succeeds k).mp (by simpa [check] using yes)
    exact ⟨δ,model,by simp [JointPartWaiting.Satisfies],by simp [listed,edges]⟩
  | cons q qs =>
    simp only [check,List.isEmpty_cons,Bool.false_eq_true,ite_false,Bool.and_eq_true,
      List.all_eq_true,List.any_eq_true] at yes
    obtain ⟨live,es,branch,ok⟩ := yes
    obtain ⟨μ,solved⟩ := (succeeds _).mp ok
    exact recover fs q.wanted w k _ live branch solved

theorem sound (fs : Addr O → List σ.functionSymbols) (w : World σ O) (k : Knowledge σ)
    (qs : List (Request σ O)) (yes : check fs w k qs = true) : possible w k qs := by
  obtain ⟨δ,m,s,_⟩ := sound_on fs w k qs yes
  exact ⟨δ,m,s⟩

/-- Full coverage is only needed to treat a failed search as definitive.
It suffices for the heads along one satisfying model to be listed. -/
theorem complete_on (fs : Addr O → List σ.functionSymbols) (w : World σ O) (k : Knowledge σ)
    (qs : List (Request σ O)) {δ : Subst σ} (model : Unifies δ k)
    (sat : JointPartWaiting.Satisfies w qs δ) (catalogue : listed fs w δ qs) :
    check fs w k qs = true := by
  cases qs with
  | nil => simpa [check] using (succeeds k).mpr ⟨δ,model⟩
  | cons q qs =>
    simp only [check,List.isEmpty_cons,Bool.false_eq_true,ite_false,Bool.and_eq_true,List.all_eq_true,List.any_eq_true]
    obtain ⟨es,branch,μ,ok⟩ := extend_model fs q.wanted w k _ δ model sat catalogue
    refine ⟨?_,es,branch,(succeeds _).mpr ⟨μ,ok⟩⟩
    intro y h; obtain ⟨_,here,_⟩ := sat y h; simp [here]

theorem listed_exact (fs : Addr O → List σ.functionSymbols)
    (w : World σ O) (k : Knowledge σ) (qs : List (Request σ O)) :
    check fs w k qs = true ↔ ∃ δ, Unifies δ k ∧ JointPartWaiting.Satisfies w qs δ ∧ listed fs w δ qs := by
  refine ⟨sound_on fs w k qs,?_⟩
  rintro ⟨δ,m,s,heads⟩; exact complete_on fs w k qs m s heads

theorem exact_of_complete (fs : Addr O → List σ.functionSymbols) (all : ∀ a f, f ∈ fs a)
    (w : World σ O) (k : Knowledge σ) (qs : List (Request σ O)) :
    check fs w k qs = true ↔ possible w k qs := by
  refine ⟨sound fs w k qs,?_⟩
  rintro ⟨δ,m,s⟩; exact complete_on fs w k qs m s (covered all s)

theorem refute (fs : Addr O → List σ.functionSymbols) (w : World σ O)
    (k : Knowledge σ) (qs : List (Request σ O))
    (no : ∀ δ, Unifies δ k → JointPartWaiting.Satisfies w qs δ → ¬listed fs w δ qs) :
    check fs w k qs = false := by
  apply Bool.eq_false_iff.mpr
  intro h; obtain ⟨δ,m,s,heads⟩ := sound_on fs w k qs h
  exact no δ m s heads

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPortPossibility
