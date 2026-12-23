module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.EquationImages

/-!
# Images of steps selected by a relation provider

A direct projection names its argument by position. Compare the output
ports and the *instantiated* argument types at the generic call. The
substitution law then handles all environments, including a dependent
result whose index is one of the inputs.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open DependentJudgments IndCompiler.Contextual
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstantExpansion (expand)
open Motion (Endpoint Query)
open Service (actualTypes matchesCall)

variable {A B : Program} {a : ActionOf A B} {n m : Nat}

namespace DirectPorts

def atHeader (a : ActionOf A B) (src dst : String) (i : Fin A.root.judgments.length) : Bool :=
  let header := (A.root.judgments.get i).header
  if header.name == src && header.observation == .ordinary then
    let out := a.val.ports i
    let received := (B.root.judgments.get out.index).header
    received.name == dst && received.observation == .ordinary &&
      decide (forward out.values = forward ids ∧
        actualTypes out = (forward (A.root.judgments.get i).telescope.lookup).map
          (expand a.val.symbols))
  else true

def project (a : ActionOf A B) (p : PortProjection) : PortProjection :=
  ⟨expand a.val.symbols p.type,none,p.slots⟩

def same (a : ActionOf A B) (s t : Service) : Bool :=
  match s.types with
  | .projected types l r =>
    l.head.isNone && r.head.isNone &&
      decide (t.types = .projected (types.map (expand a.val.symbols)) (project a l) (project a r)) &&
      (List.finRange A.root.judgments.length).all (atHeader a s.name t.name)
  | _ => false

private theorem forward_subst (σ : Assignment m n) {k : Nat} (xs : Assignment k m) :
    (forward xs).map (subst σ) = forward (fun i => subst σ (xs i)) := by
  simp [forward,List.map_ofFn,Function.comp_def]

theorem header {src dst : String} {c : Call A.root.judgments n} {types : List (Term 0)}
    (keep : atHeader a src dst c.index)
    (name : (A.root.judgments.get c.index).header.name == src) (matchSrc : matchesCall c types) :
    (B.root.judgments.get (a.val.call c).index).header.name == dst ∧
    matchesCall (a.val.call c) (types.map (expand a.val.symbols)) ∧
    forward (a.val.call c).values = (forward c.values).map (expand a.val.symbols) := by
  obtain ⟨ordinary,aligned⟩ := Bool.and_eq_true_iff.mp matchSrc
  have original := of_decide_eq_true aligned
  simp only [atHeader,name,ordinary,Bool.and_self,ite_true,Bool.and_eq_true,decide_eq_true_eq] at keep
  obtain ⟨⟨label,kind⟩,fields,typed⟩ := keep
  refine ⟨label,Bool.and_eq_true_iff.mpr ⟨kind,decide_eq_true ?_⟩,?_⟩
  · have moved : actualTypes (a.val.call c) =
        (actualTypes (a.val.ports c.index)).map (subst (a.val.arguments c.values)) := by
      simp only [actualTypes,OpenAction.call,Call.atSub,forward_subst,subst_comp]
    rw [moved,typed]
    unfold OpenAction.arguments
    have columns := congrArg (List.map (expand a.val.symbols)) original
    simpa only [actualTypes,forward,List.map_ofFn,List.map_map,Function.comp_def,
      ConstantExpansion.expand_subst,ConstantExpansion.expand_liftClosed] using columns
  · rw [OpenAction.call,Call.forward_atSub,fields]
    simp [forward,List.map_ofFn,Function.comp_def,OpenAction.arguments,ids,subst]

theorem projected_slots {α β : Type} (f : α → β) (xs : List α) (is : List Nat) :
    is.mapM (fun j => (xs.map f)[j]?) = (is.mapM (xs[·]?)).map (List.map f) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.mapM_cons,List.mapM_cons,ih,List.getElem?_map]
    cases xs[i]? <;> cases is.mapM (xs[·]?) <;> rfl

theorem endpoint {p : PortProjection} {e : Entry} {xs : List (Term n)} {x : Endpoint n}
    (direct : p.head = none) (seen : p.apply A.root.entry xs = some x) :
    (project a p).apply e (xs.map (expand a.val.symbols)) = some (a.val.endpoint x) := by
  simp only [PortProjection.apply,direct] at seen
  obtain ⟨ys,parts,rest⟩ := Option.bind_eq_some_iff.mp seen
  cases ys with
  | nil => contradiction
  | cons y ys =>
    cases ys with
    | nil =>
      cases rest
      simp only [project,PortProjection.apply,projected_slots,parts,OpenAction.endpoint,
        ConstantExpansion.expand_liftClosed,Option.map_some,List.map_cons,List.map_nil]
      rfl
    | cons => contradiction

theorem child {s t : Service} {x y : Query A.root} (aligned : same a s t)
    (part : s.child A.root x = some y) :
    t.child B.root (a.val.sequent x) = some (a.val.sequent y) := by
  cases h : s.types with
  | projected types l r =>
    obtain ⟨n,Γ,hs,g⟩ := x
    cases g with
    | judgment c =>
      simp only [same,h,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at aligned
      obtain ⟨⟨⟨hl,hr⟩,shape⟩,all⟩ := aligned
      by_cases name : (A.root.judgments.get c.index).header.name = s.name
      · by_cases input : matchesCall c types
        · cases first : l.apply A.root.entry (forward c.values) with
          | none => simp [Service.child,h,input,first,guard] at part
          | some u =>
            cases second : r.apply A.root.entry (forward c.values) with
            | none => simp [Service.child,h,input,first,second,guard] at part
            | some v =>
              simp [Service.child,h,name,input,first,second,guard,-List.get_eq_getElem] at part
              subst y
              have ports := List.all_eq_true.mp all c.index (List.mem_finRange _)
              obtain ⟨label,fits,args⟩ := header (c := c) ports (beq_iff_eq.mpr name) input
              simp [-List.get_eq_getElem,Service.child,OpenAction.sequent,OpenAction.goal,shape,eq_of_beq label,fits,args,
                endpoint (a := a) (e := B.root.entry) hl first,
                endpoint (a := a) (e := B.root.entry) hr second,guard]
        · simp [Service.child,h,input,guard] at part
      · simp [Service.child,name,guard,-List.get_eq_getElem] at part
    | _ => simp [Service.child] at part
  | _ => simp [same,h] at aligned

end DirectPorts

/-- Each source service has its own receiving address. This condition
does not require equal service lists. -/
def projected (a : ActionOf A B) :=
  A.services.all fun s => B.services.any (DirectPorts.same a s)

theorem projection_at (ok : projected a) {x y : Query A.root} {i : Nat}
    (part : A.child (.inr i) x = some y) :
    ∃ j, B.child (.inr j) (a.val.sequent x) = some (a.val.sequent y) := by
  obtain ⟨s,here,inside⟩ := Option.bind_eq_some_iff.mp part
  obtain ⟨t,mem,matchDst⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp ok s (List.mem_of_getElem? here))
  obtain ⟨j,hj,placed⟩ := List.mem_iff_getElem.mp mem
  exact ⟨j,Option.bind_eq_some_iff.mpr ⟨t,(List.getElem?_eq_getElem hj).trans (congrArg some placed),
    DirectPorts.child matchDst inside⟩⟩

theorem projected_only (ok : projected a) {s : Service} (here : s ∈ A.services) :
    ∃ ts l r, s.types = .projected ts l r := by
  obtain ⟨t,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok s here)
  cases spec : s.types <;> simp [DirectPorts.same,spec] at law ⊢

#print axioms projection_at

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
