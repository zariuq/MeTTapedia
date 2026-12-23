module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedScheduleEmbedding
public import Mettapedia.GSLT.Compilation.Correctness.OrderedNativeTyped

/-!
# Typed readback of a path with independently chosen stage sorts

Each receiving rule has its own typed derivation and full visit
record, including the choices for all recursive premises. Intermediate
sorts are allowed to change. A finite list of intermediate sorts and
a single formation round suffice to recover any such chain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Schedule

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapTypeExpr)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open ContextualReduction (Judgment)
open TypedOccurrences (Support)
open Native.Typed (rootOf)

inductive Chain (B : Stage) (F : FreeTypeContext) (Γ : List TypeExpr) :
    TypeExpr → TypeExpr → List Call → List B.Visit → Prop
  | nil (s : TypeExpr) : Chain B F Γ s s [] []
  | cons {p : B.Visit} {s t u : TypeExpr} {cs : List Call} {ps : List B.Visit} :
      p.question = ⟨F,Γ,s,t⟩ → p.observed → Chain B F Γ t u cs ps →
      Chain B F Γ s u (rootOf p :: cs) (p :: ps)

variable {A B C : Stage} {F : FreeTypeContext} {Γ : List TypeExpr} {s t u : TypeExpr}
    {cs ds : List Call} {ps qs : List B.Visit}

namespace Chain

theorem append (left : Chain B F Γ s t cs ps) (right : Chain B F Γ t u ds qs) :
    Chain B F Γ s u (cs ++ ds) (ps ++ qs) := by
  induction left with
  | nil => exact right
  | cons seen ok _ ih => exact .cons seen ok (ih right)

theorem calls (h : Chain B F Γ s t cs ps) : ps.map rootOf = cs := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => rw [List.map_cons,ih]

theorem observed (h : Chain B F Γ s t cs ps) : ∀ p ∈ ps, p.observed := by
  induction h with
  | nil => exact fun _ mem => nomatch mem
  | cons _ ok _ ih =>
    intro p mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ok
    · exact ih p m

theorem support (h : Chain B F Γ s t cs ps) :
    ∃ keys, ∀ G, Support.Retains F G keys →
      Chain B G Γ s t cs (ps.map (fun p => p.under G)) := by
  induction h with
  | nil => exact ⟨[],fun _ _ => .nil _⟩
  | @cons p s t u cs ps seen ok _ ih =>
    obtain ⟨xs,head⟩ := p.supported ok
    obtain ⟨ys,tail⟩ := ih
    refine ⟨xs ++ ys,fun G holds => ?_⟩
    rw [List.map_cons]
    refine .cons (p := p.under G) (t := t) ?_ (head G ?_) (tail G holds.right)
    · simp [Stage.Visit.under,seen]
    · rw [seen]
      exact holds.left

def recover (B : Stage) (F : FreeTypeContext) (Γ : List TypeExpr) (n : Nat) :
    TypeExpr → TypeExpr → List Call → List TypeExpr → List (List B.Visit)
  | s,t,[],[] => if s = t then [[]] else []
  | s,t,[c],[] =>
    if c.depth = 0 then (B.recover ⟨F,Γ,s,t⟩ c.start c.proof c.finish n).map (fun p => [p])
    else []
  | s,t,c :: d :: cs,u :: us =>
    if c.depth = 0 then (B.recover ⟨F,Γ,s,u⟩ c.start c.proof c.finish n).flatMap fun p =>
      (recover B F Γ n u t (d :: cs) us).map (List.cons p)
    else []
  | _,_,_,_ => []

theorem recovered {n : Nat} {ports : List TypeExpr}
    (hit : ps ∈ recover B F Γ n s t cs ports) : Chain B F Γ s t cs ps := by
  induction ports generalizing cs ps s with
  | nil =>
    match cs with
    | [] =>
      rw [recover] at hit
      split at hit
      · rename_i eq
        obtain rfl := List.mem_singleton.mp hit
        subst t
        exact .nil _
      · contradiction
    | [⟨d,x,w,y⟩] =>
      rw [recover] at hit
      split at hit
      · rename_i zero
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hit
        obtain ⟨question,rfl,rfl,rfl,ok⟩ := B.recovered _ _ _ _ _ _ hp
        change d = 0 at zero
        subst d
        exact .cons question ok (.nil _)
      · contradiction
    | _ :: _ :: _ => simp [recover] at hit
  | cons u us ih =>
    match cs with
    | [] | [_] => simp [recover] at hit
    | ⟨d,x,w,y⟩ :: c :: cs =>
      rw [recover] at hit
      split at hit
      · rename_i zero
        obtain ⟨p,hp,rest⟩ := List.mem_flatMap.mp hit
        obtain ⟨qs,tail,rfl⟩ := List.mem_map.mp rest
        obtain ⟨question,rfl,rfl,rfl,ok⟩ := B.recovered _ _ _ _ _ _ hp
        change d = 0 at zero
        subst d
        exact .cons question ok (ih tail)
      · contradiction

theorem eventual (h : Chain B F Γ s t cs ps) :
    ∃ ports k, ∀ n ≥ k, ps ∈ recover B F Γ n s t cs ports := by
  induction h with
  | nil => exact ⟨[],0,fun _ _ => by simp [recover]⟩
  | @cons p s t u cs ps seen ok rest ih =>
    obtain ⟨m,head⟩ := B.supplied ⟨F,Γ,s,t⟩ p.before p.proof p.after p ⟨seen,rfl,rfl,rfl,ok⟩
    cases cs with
    | nil =>
      cases rest
      refine ⟨[],m,fun n le => ?_⟩
      rw [recover,ite_eq_left (show (rootOf p).depth = 0 from rfl)]
      exact List.mem_map_of_mem (head n le)
    | cons c cs =>
      obtain ⟨ports,k,tail⟩ := ih
      refine ⟨t :: ports,max m k,fun n le => ?_⟩
      rw [recover,ite_eq_left (show (rootOf p).depth = 0 from rfl)]
      exact List.mem_flatMap.mpr ⟨p,head n (le_trans (le_max_left ..) le),
        List.mem_map_of_mem (tail n (le_trans (le_max_right ..) le))⟩

theorem complete :
    (∃ ports n, ps ∈ recover B F Γ n s t cs ports) ↔ Chain B F Γ s t cs ps := by
  constructor
  · rintro ⟨_,_,hit⟩
    exact recovered hit
  · intro h
    obtain ⟨ports,k,ok⟩ := eventual h
    exact ⟨ports,k,ok k le_rfl⟩

#print axioms support
#print axioms complete

end Chain
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Schedule
