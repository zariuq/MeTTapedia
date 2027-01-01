module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedNativePremises

/-!
# Checked images of unrestricted native proof trees

Each receiving rule must take the same sequence of interpreted actions.
This covers recursive calls, the local subjects of freshness guards,
the actual request to a provider, and each position of a quantified
collection. The surrounding bindings pass to the next premise only
after the local test succeeds. No external depth bound is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

mutual
def height : Witness → Nat
  | .rule _ _ ws => levels ws + 1
  | .premiseStep d _ _ _ => height d
  | .forAll ws => levels ws
  | .base _ => 0

def levels : List Witness → Nat
  | [] => 0
  | w :: ws => max (height w) (levels ws)
end

variable {v : View} {E F G : RelationEnv} {L K M : LanguageDef.Source} {f g : Image}
    {s : Frame} {bs z : Bindings} {ps : List Premise} {ws : List Witness}
    {a : Call} {ms : List Mark}

mutual
theorem one_bound : ∀ (w : Witness) {s : Frame} {bs z : Bindings} {p : Premise} {ms : List Mark},
    one v E L s bs p w = some (ms,z) → ∀ c ∈ calls ms, height c.proof ≤ height w
  | .base result,_,_,_,_,_,h => by
    rw [one] at h
    obtain ⟨m,hit,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    simp [calls,base_empty v E L hit]
  | .premiseStep d y ms result,_,_,_,_,_,h => by
    rw [one] at h
    obtain ⟨⟨c,r⟩,hit,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    simp only [extract,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨⟨l,r⟩,_,inst,_,_,_,_,_,eq,_⟩ := hit
    cases eq
    simp [calls,Mark.step?,height]
  | .rule ..,_,_,_,_,_,h => by cases h
  | .forAll ws,_,_,_,p,_,h => by
    cases p <;> try cases h
    obtain ⟨k,ts,ns,_,read,rfl,_⟩ := (group_iff v E L).mp h
    exact members_bound ws 0 (ms := ns) read

theorem members_bound : ∀ (ws : List Witness) (i : Nat) {s : Frame} {bs : Bindings}
    {x : String} {p : Premise} {ts : List Pattern} {ms : List Mark},
    members v E L s bs x p i ts ws = some ms → ∀ c ∈ calls ms, height c.proof ≤ levels ws
  | [],_,_,_,_,_,ts,_,h => by
    cases ts <;> cases h
    exact fun _ h => nomatch h
  | w :: ws,i,_,_,_,_,ts,_,h => by
    cases ts with
    | nil => cases h
    | cons t ts =>
      simp only [members,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨⟨here,z⟩,hit,rest,found,rfl⟩ := h
      intro c mem
      change c ∈ calls (here ++ rest) at mem
      rw [calls_append] at mem
      rcases List.mem_append.mp mem with first | left
      · exact le_trans (one_bound w hit c first) (le_max_left _ _)
      · exact le_trans (members_bound ws (i+1) found c left) (le_max_right _ _)
end

theorem sequence_bound (h : sequence v E L s bs ps ws = some (ms,z)) :
    ∀ c ∈ calls ms, height c.proof ≤ levels ws := by
  induction ps generalizing s bs ws ms with
  | nil =>
    cases ws with
    | nil => cases h; exact fun _ h => nomatch h
    | cons => cases h
  | cons p ps ih =>
    cases ws with
    | nil => cases h
    | cons w ws =>
      simp only [sequence,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨here,m⟩,head,⟨rest,t⟩,tail,rfl,rfl⟩ := h
      intro c mem
      rw [calls_append] at mem
      rcases List.mem_append.mp mem with first | left
      · exact le_trans (one_bound w head c first) (le_max_left _ _)
      · exact le_trans (ih tail c left) (le_max_right _ _)

theorem smaller (h : read v E L a = some ms) :
    ∀ c ∈ calls ms, height c.proof < height a.proof := by
  obtain ⟨d,x,w,y⟩ := a
  cases w <;> try contradiction
  case rule i b ws =>
    simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r,_,_,_,⟨marks,final⟩,seen,_,_,rfl⟩ := h
    exact fun c mem => Nat.lt_succ_of_le (sequence_bound seen c mem)

inductive Linked (v : View) (f : Image) (E : RelationEnv) (L : LanguageDef.Source)
    (F : RelationEnv) (K : LanguageDef.Source) : Call → Prop
  | rule {a : Call} {ms : List Mark} :
      read v E L a = some ms →
      read v F K (f.plan.send a) = some (ms.map f.mark) →
      (∀ c ∈ calls ms, Linked v f E L F K c) → Linked v f E L F K a

namespace Linked

theorem sound (h : Linked v f E L F K a) :
    a.valid E L ∧ (f.plan.send a).valid F K := by
  induction h with
  | rule seen received _ ih =>
    refine ⟨(read_iff v E L _).mp ⟨_,seen,fun c mem => (ih c mem).1⟩,
      (read_iff v F K _).mp ⟨_,received,?_⟩⟩
    intro d mem
    rw [Image.call_map] at mem
    obtain ⟨c,hit,rfl⟩ := List.mem_map.mp mem
    exact (ih c hit).2

theorem identity {a : Call} (ok : a.valid E L) : Linked v .identity E L E L a := by
  obtain ⟨ms,seen,all⟩ := (read_iff v E L a).mpr ok
  refine .rule seen ?_ (fun c h => identity (all c h))
  rw [show Image.identity.plan = Plan.identity from rfl,Plan.send_id,seen,
    show Image.identity.mark = id from funext Image.mark_id,List.map_id]
termination_by height a.proof
decreasing_by exact smaller seen c h

theorem compose (left : Linked v f E L F K a)
    (right : Linked v g F K G M (f.plan.send a)) :
    Linked v (f.comp g) E L G M a := by
  induction left with
  | @rule a ms seen moved _ ih =>
    cases right with
    | rule through last children =>
      obtain rfl := Option.some.inj (through.symm.trans moved)
      refine .rule seen ?_ (fun c h => ih c h (children _ ?_))
      · rw [show (f.comp g).plan = f.plan.comp g.plan from rfl,Plan.send_comp,last,List.map_map]
        exact congrArg some (List.map_congr_left fun c _ => (f.mark_comp g c).symm)
      · rw [Image.call_map]
        exact List.mem_map_of_mem h

theorem factor (left : Linked v f E L F K a) :
    Linked v (f.comp g) E L G M a ↔ Linked v g F K G M (f.plan.send a) := by
  refine ⟨?_,left.compose⟩
  induction left with
  | @rule a ms seen moved _ ih =>
    intro h
    cases h with
    | rule origin last children =>
      obtain rfl := Option.some.inj (origin.symm.trans seen)
      refine .rule moved ?_ ?_
      · rw [← Plan.send_comp,List.map_map]
        rw [show (f.comp g).plan = f.plan.comp g.plan from rfl] at last
        rw [last]
        exact congrArg some (List.map_congr_left fun c _ => f.mark_comp g c)
      · intro d mem
        rw [Image.call_map] at mem
        obtain ⟨c,hit,rfl⟩ := List.mem_map.mp mem
        exact ih c hit (children c hit)

/-- The target at a particular position has the translated contents
of that position. Equal sibling requests still occupy separate positions. -/
theorem at_index (h : Linked v f E L F K a) (seen : read v E L a = some ms)
    {i : Nat} {m : Mark} (atMark : ms[i]? = some m) :
    (read v F K (f.plan.send a)).bind (·[i]?) = some (f.mark m) := by
  cases h with
  | rule first last _ =>
    obtain rfl := Option.some.inj (first.symm.trans seen)
    rw [last,Option.bind_some,List.getElem?_map,atMark]
    rfl

end Linked

def visit (v : View) (f : Image) (E : RelationEnv) (L : LanguageDef.Source) (F : RelationEnv)
    (K : LanguageDef.Source) : Nat → Call → Bool
  | 0,_ => false
  | n+1,a =>
    match read v E L a with
    | none => false
    | some ms => decide (read v F K (f.plan.send a) = some (ms.map f.mark)) &&
        (calls ms).all (visit v f E L F K n)

def accepts (v : View) (f : Image) (E : RelationEnv) (L : LanguageDef.Source) (F : RelationEnv)
    (K : LanguageDef.Source) (a : Call) := visit v f E L F K (height a.proof) a

theorem verified {n : Nat} (yes : visit v f E L F K n a) : Linked v f E L F K a := by
  induction n generalizing a with
  | zero => contradiction
  | succ n ih =>
    rw [visit] at yes
    split at yes
    · contradiction
    · rename_i marks seen
      obtain ⟨image,all⟩ := Bool.and_eq_true_iff.mp yes
      exact .rule seen (of_decide_eq_true image) (fun c mem => ih (List.all_eq_true.mp all c mem))

theorem accepts_iff : accepts v f E L F K a ↔ Linked v f E L F K a := by
  refine ⟨verified,?_⟩
  intro valid
  suffices ∀ n ≥ height a.proof, visit v f E L F K n a by exact this _ le_rfl
  induction valid with
  | @rule a ms seen moved _ ih =>
    intro n enough
    cases n with
    | zero =>
      obtain ⟨d,x,w,y⟩ := a
      cases w <;> contradiction
    | succ n =>
      rw [visit,seen]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true moved,List.all_eq_true.mpr fun c mem =>
        ih c mem n (Nat.le_of_lt_succ (lt_of_lt_of_le (smaller seen c mem) enough))⟩

theorem identity_iff (v : View) (E : RelationEnv) (L : LanguageDef.Source) (a : Call) :
    accepts v .identity E L E L a ↔ checkStep E L a.start a.proof = some a.finish := by
  rw [accepts_iff,checkStep_eq_some_iff]
  exact ⟨fun h => h.sound.1,Linked.identity⟩

theorem domain_iff (v : View) (E : RelationEnv) (L : LanguageDef.Source) (a : Call) :
    (∃ (f : Image) (F : RelationEnv) (K : LanguageDef.Source), accepts v f E L F K a) ↔
      checkStep E L a.start a.proof = some a.finish := by
  rw [checkStep_eq_some_iff]
  exact ⟨fun ⟨_,_,_,h⟩ => (accepts_iff.mp h).sound.1,
    fun valid => ⟨.identity,E,L,accepts_iff.mpr (Linked.identity valid)⟩⟩

#print axioms identity_iff
#print axioms domain_iff
#print axioms Linked.factor
#print axioms Linked.at_index

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native
