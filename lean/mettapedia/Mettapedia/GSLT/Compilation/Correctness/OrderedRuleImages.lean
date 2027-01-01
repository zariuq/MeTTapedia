module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedStepPremises

/-!
# Source-driven rule images with arbitrary step premises

A plan interprets operations and selects receiving rule occurrences.
It acts on every binding and every selected child, retaining order and
multiplicity. The local admission test requires the target rule to ask
for exactly the translated requests at the same local depths. It does
not enumerate proofs of the target endpoints.

The structural bound on checking a fixed source proof is computed from
the proof itself. The test only covers trees built from rule steps and
step premises. It can fail on a genuine source firing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Control (SyntaxAction)


mutual
def height : Witness → Nat
  | .rule _ _ ws => levels ws + 1
  | .premiseStep d _ _ _ => height d
  | _ => 0

def levels : List Witness → Nat
  | [] => 0
  | w :: ws => max (height w) (levels ws)
end

variable {s : Frame} {bs result : Bindings} {ps : List Premise} {ws : List Witness}
  {cs : List Call} {L K M : LanguageDef.Source} {a : Call}

theorem levels_bound (h : ordered s bs ps ws = some (cs,result)) :
    ∀ c ∈ cs, height c.proof ≤ levels ws := by
  induction ps generalizing s bs ws cs with
  | nil =>
    cases ws with
    | nil => cases h; exact fun _ h => nomatch h
    | cons => cases h
  | cons p ps ih =>
    cases ws with
    | nil => cases h
    | cons w ws =>
      simp only [ordered,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨first,m⟩,head,⟨rest,t⟩,tail,rfl,rfl⟩ := h
      intro c member
      rcases List.mem_cons.mp member with rfl | later
      · cases w <;> try contradiction
        case premiseStep d u ms z =>
          simp only [extract,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
            Option.some.injEq,Prod.mk.injEq] at head
          obtain ⟨⟨l,r⟩,_,inst,_,_,_,_,_,eq,_⟩ := head
          cases eq
          exact le_max_left _ _
      · exact le_trans (ih tail c later) (le_max_right _ _)

abbrev Call.read (L : LanguageDef.Source) (a : Call) := children L a.start a.proof a.finish

theorem smaller (h : a.read L = some cs) :
    ∀ c ∈ cs, height c.proof < height a.proof := by
  obtain ⟨d,x,w,y⟩ := a
  change children L x w y = some cs at h
  cases w <;> try contradiction
  case rule i b ws =>
    simp only [children,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r,_,_,_,⟨calls,final⟩,read,_,_,rfl⟩ := h
    exact fun c mem => Nat.lt_succ_of_le (levels_bound read c mem)

structure Plan where
  term : Pattern → Pattern
  natural : SyntaxAction term
  site : Nat → Nat

namespace Plan

def identity : Plan := ⟨id,.identity,id⟩
def comp (f g : Plan) : Plan := ⟨g.term ∘ f.term,f.natural.comp g.natural,g.site ∘ f.site⟩
def templates (images : Control.OperatorTemplates.Action) (sites : Nat → Nat) : Plan :=
  ⟨Control.OperatorTemplates.term images,.templates images,sites⟩

variable (f g : Plan)

mutual
def proof : Witness → Witness
  | .rule i b ws => .rule (f.site i) (Expansion.values f.term b) (proofs ws)
  | .premiseStep d y ms z => .premiseStep (proof d) (f.term y) (Expansion.values f.term ms) (Expansion.values f.term z)
  | .base z => .base (Expansion.values f.term z)
  | .forAll ds => .forAll (proofs ds)

def proofs : List Witness → List Witness
  | [] => []
  | w :: ws => proof w :: proofs ws
end

def send (a : Call) : Call := ⟨a.depth,f.term a.start,f.proof a.proof,f.term a.finish⟩

theorem values_comp (bs : Bindings) :
    Expansion.values (f.comp g).term bs = Expansion.values g.term (Expansion.values f.term bs) := by
  simp [Expansion.values,List.map_map,Function.comp_def,comp]

mutual
theorem proof_comp : ∀ w, (f.comp g).proof w = g.proof (f.proof w)
  | .rule .. => by simp only [proof,proofs_comp,values_comp]; rfl
  | .forAll .. => by simp only [proof,proofs_comp]
  | .base .. => by simp only [proof,values_comp]
  | .premiseStep .. => by simp only [proof,proof_comp,values_comp]; rfl

theorem proofs_comp : ∀ ws, (f.comp g).proofs ws = g.proofs (f.proofs ws)
  | [] => rfl
  | _ :: _ => by simp only [proofs,proof_comp,proofs_comp]
end

mutual
theorem proof_id : ∀ w, identity.proof w = w
  | .rule .. => by simp only [proof,proofs_id,show identity.term = id from rfl,Expansion.values_id];rfl
  | .forAll .. => by simp only [proof,proofs_id]
  | .base .. => by simp only [proof,show identity.term = id from rfl,Expansion.values_id]
  | .premiseStep .. => by simp only [proof,proof_id,show identity.term = id from rfl,Expansion.values_id];rfl

theorem proofs_id : ∀ ws, identity.proofs ws = ws
  | [] => rfl
  | _ :: _ => by simp only [proofs,proof_id,proofs_id]
end

theorem send_id (a : Call) : identity.send a = a := by
  rw [send,proof_id]
  rfl

theorem send_comp (a : Call) : (f.comp g).send a = g.send (f.send a) := by
  simp only [send,proof_comp]
  rfl

theorem scopes {n : Nat} (a : Call)
    (start : a.start.isWellScopedAt (n+a.depth))
    (finish : a.finish.isWellScopedAt (n+a.depth)) :
    (f.send a).start.isWellScopedAt (n+(f.send a).depth) ∧
    (f.send a).finish.isWellScopedAt (n+(f.send a).depth) :=
  ⟨f.natural.scopedAt start,f.natural.scopedAt finish⟩

end Plan

inductive Linked (f : Plan) (L K : LanguageDef.Source) : Call → Prop
  | rule {a : Call} {cs : List Call} :
      a.read L = some cs → (f.send a).read K = some (cs.map f.send) →
      (∀ c ∈ cs, Linked f L K c) → Linked f L K a

variable {f g : Plan}

namespace Linked

theorem sound (h : Linked f L K a) (source target : Engine.RelationEnv) :
    a.valid source L ∧ (f.send a).valid target K := by
  induction h with
  | rule read moved _ ih =>
    refine ⟨(children_iff.mp ⟨_,read,fun c mem => (ih c mem).1⟩).2,
      (children_iff.mp ⟨_,moved,?_⟩).2⟩
    intro d mem
    obtain ⟨c,hit,rfl⟩ := List.mem_map.mp mem
    exact (ih c hit).2

theorem source (h : Linked f L K a) : Linked .identity L L a := by
  induction h with
  | rule read _ _ ih =>
    exact .rule read (by rw [Plan.send_id,read,show Plan.identity.send = id from funext Plan.send_id,List.map_id]) ih

theorem compose (left : Linked f L K a) (right : Linked g K M (f.send a)) :
    Linked (f.comp g) L M a := by
  induction left with
  | @rule a cs read moved _ ih =>
    cases right with
    | rule through last children =>
      obtain rfl := Option.some.inj (through.symm.trans moved)
      refine .rule read ?_ (fun c h => ih c h (children _ (List.mem_map_of_mem h)))
      rw [Plan.send_comp,last,List.map_map]
      exact congrArg some (List.map_congr_left fun c _ => (f.send_comp g c).symm)

/-- Once an intermediate derivation exists with precisely the selected
positions, passing the composite test is equivalent to passing the
second test on that derivation. -/
theorem factor (left : Linked f L K a) :
    Linked (f.comp g) L M a ↔ Linked g K M (f.send a) := by
  refine ⟨?_,left.compose⟩
  induction left with
  | @rule a cs read moved _ ih =>
    intro h
    cases h with
    | rule origin last children =>
      obtain rfl := Option.some.inj (origin.symm.trans read)
      refine .rule moved ?_ ?_
      · rw [← Plan.send_comp,last,List.map_map]
        exact congrArg some (List.map_congr_left fun c _ => f.send_comp g c)
      · intro d mem
        obtain ⟨c,hit,rfl⟩ := List.mem_map.mp mem
        exact ih c hit (children c hit)

/-- The receiver's i-th call is the actual image of the i-th source
call. This includes repeated proofs and the depth of every opening. -/
theorem at_index (h : Linked f L K a) (read : a.read L = some cs)
    {i : Nat} {c : Call} (atCall : cs[i]? = some c) :
    ((f.send a).read K).bind (·[i]?) = some (f.send c) ∧ Linked f L K c := by
  cases h with
  | rule source target all =>
    obtain rfl := Option.some.inj (source.symm.trans read)
    exact ⟨by rw [target,Option.bind_some,List.getElem?_map,atCall]; rfl,
      all c (List.mem_of_getElem? atCall)⟩

end Linked

def visit (f : Plan) (L K : LanguageDef.Source) : Nat → Call → Bool
  | 0,_ => false
  | n+1,a =>
    match a.read L with
    | none => false
    | some cs => decide ((f.send a).read K = some (cs.map f.send)) && cs.all (visit f L K n)

def accepts (f : Plan) (L K : LanguageDef.Source) (a : Call) := visit f L K (height a.proof) a

theorem verified {n : Nat} (yes : visit f L K n a) : Linked f L K a := by
  induction n generalizing a with
  | zero => contradiction
  | succ n ih =>
    rw [visit] at yes
    split at yes
    · contradiction
    · rename_i cs read
      obtain ⟨image,all⟩ := Bool.and_eq_true_iff.mp yes
      exact .rule read (of_decide_eq_true image) (fun c mem => ih (List.all_eq_true.mp all c mem))

theorem accepts_iff : accepts f L K a ↔ Linked f L K a := by
  refine ⟨verified,?_⟩
  intro valid
  suffices ∀ n ≥ height a.proof, visit f L K n a by exact this _ le_rfl
  induction valid with
  | @rule a cs read moved _ ih =>
    intro n enough
    cases n with
    | zero =>
      obtain ⟨d,x,w,y⟩ := a
      change children L x w y = some cs at read
      cases w <;> contradiction
    | succ n =>
      rw [visit,read]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true moved,List.all_eq_true.mpr fun c mem =>
        ih c mem n (Nat.le_of_lt_succ (lt_of_lt_of_le (smaller read c mem) enough))⟩

#print axioms Linked.sound
#print axioms Linked.compose
#print axioms Linked.factor
#print axioms Linked.at_index
#print axioms accepts_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered
