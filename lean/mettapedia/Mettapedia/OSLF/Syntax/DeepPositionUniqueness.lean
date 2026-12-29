module

public import Mettapedia.OSLF.Syntax.DeepPositionEnumeration
public import Mathlib.Data.List.Nodup

/-!
# Each linear position is listed once

The two branches of the argument search are distinguished by a count
in the head. Exchange is injective, so passing through a binder cannot
identify two different positions. No decidable equality of terms or
operators is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.DeepPositions

variable {S : Signature} {Γ : Ctx S} {c s : S.Srt} {bs : List S.Srt}
    {as : List (List S.Srt × S.Srt)} {head : Term S (bs ++ Γ) s}

private def termData {t : Term S Γ s} (p : LinearRedexPosition S Γ s t) :
    Σ d, Term S (d :: Γ) s × Term S Γ d := ⟨p.carrier,p.ctxt,p.redex⟩

private def argsData {args : Args S as Γ} (p : ArgsPosition S as Γ args) :
    Σ d, Args S as (d :: Γ) × Term S Γ d := ⟨p.carrier,p.ctxt,p.redex⟩

private theorem op_injective (o : S.Op s) (args : Args S (S.arity o) Γ) :
    Function.Injective (opPosition o (args := args)) := by
  rintro ⟨a,K,r,_,_⟩ ⟨b,L,t,_,_⟩ eq
  have same : a = b := congrArg (fun p => p.carrier) eq
  subst b
  have both := congrArg termData eq
  simp [termData,opPosition] at both
  obtain ⟨rfl,rfl⟩ := both
  rfl

private theorem there_injective (h : Term S (bs ++ Γ) s) (tail : Args S as Γ) :
    Function.Injective (argsThere h (tl := tail)) := by
  rintro ⟨a,K,r,_,_⟩ ⟨b,L,t,_,_⟩ eq
  have same : a = b := congrArg ArgsPosition.carrier eq
  subst b
  have both := congrArg argsData eq
  simp [argsData,argsThere] at both
  obtain ⟨rfl,rfl⟩ := both
  rfl

private theorem here_injective (tail : Args S as Γ) (p q : LinearRedexPosition S (bs ++ Γ) s head)
    (r : Term S Γ p.carrier) (t : Term S Γ q.carrier)
    (hr : rename (LinCtx.under S bs) r = p.redex) (ht : rename (LinCtx.under S bs) t = q.redex)
    (eq : here p tail r hr = here q tail t ht) : p = q := by
  obtain ⟨⟨a,K,x,plugs⟩,one⟩ := p
  obtain ⟨⟨b,L,y,plugs'⟩,one'⟩ := q
  have same : a = b := congrArg ArgsPosition.carrier eq
  subst b
  have both := congrArg argsData eq
  simp [argsData,here] at both
  obtain ⟨contexts,rfl⟩ := both
  have equal := rename_injective (LinCtx.exchStrengthener a bs) contexts
  change rename (LinCtx.under S bs) r = x at hr
  change rename (LinCtx.under S bs) r = y at ht
  have xy : x = y := hr.symm.trans ht
  cases xy
  cases equal
  rfl

private theorem here?_injective (tail : Args S as Γ) (p q : LinearRedexPosition S (bs ++ Γ) s head)
    (found : ArgsPosition S ((bs,s) :: as) Γ (.cons head tail))
    (pFound : here? tail p = some found) (qFound : here? tail q = some found) : p = q := by
  unfold here? at pFound qFound
  split at pFound
  · contradiction
  · split at qFound
    · contradiction
    · exact here_injective _ _ _ _ _ _ _ (Option.some.inj (pFound.trans qFound.symm))

private def inHead {tail : Args S as Γ}
    (p : ArgsPosition S ((bs,s) :: as) Γ (.cons head tail)) : ℕ :=
  match p.ctxt with
  | .cons h _ => countVar (weakenVar bs (.zero : Var (p.carrier :: Γ) p.carrier)) h

private theorem head_here (tail : Args S as Γ) (p : LinearRedexPosition S (bs ++ Γ) s head)
    (r : Term S Γ p.carrier) (origin : rename (LinCtx.under S bs) r = p.redex) :
    inHead (here p tail r origin) = 1 :=
  (countVar_rename_of_reflect (LinCtx.exch p.carrier bs) .zero
    (LinCtx.sameVar_exch p.carrier bs) p.ctxt).trans p.linear

private theorem head_there {tail : Args S as Γ} (p : ArgsPosition S as Γ tail) :
    inHead (argsThere head p) = 0 := countVar_rename_liftRen_succ bs head

private theorem disjoint (h : Term S (bs ++ Γ) s) (tail : Args S as Γ) :
    List.Disjoint ((positions h).filterMap (here? (bs := bs) tail)) ((arguments tail).map (argsThere h)) := by
  intro candidate left right
  obtain ⟨p,_,found⟩ := List.mem_filterMap.mp left
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp right
  unfold here? at found
  split at found
  · contradiction
  · have impossible := congrArg inHead (Option.some.inj found)
    rw [head_here,head_there] at impossible
    contradiction

mutual

theorem positions_nodup : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s), (positions t).Nodup
  | _, _, .var _ => by simp [positions]
  | _, _, .op o args => by
    rw [positions,List.nodup_cons]
    refine ⟨?_,(arguments_nodup args).map (op_injective o args)⟩
    intro member
    obtain ⟨q,_,eq⟩ := List.mem_map.mp member
    have impossible := congrArg (fun p => match p.ctxt with | .var _ => true | .op _ _ => false) eq
    contradiction

theorem arguments_nodup : ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args S as Γ),
    (arguments args).Nodup
  | _, _, .nil => by simp [arguments]
  | _, _, .cons head tail => by
    rw [arguments]
    exact ((positions_nodup head).filterMap (here?_injective tail)).append
      ((arguments_nodup tail).map (there_injective head tail)) (disjoint head tail)
end

end Mettapedia.OSLF.Binding.DeepPositions
