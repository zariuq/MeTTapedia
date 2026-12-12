module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PinnedRuleUse
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.HeapPublication

/-! # Reusing a decoded clause at an immutable node, not an occurrence grant
Resolving the chosen occurrence and path may return an old node after a
publication. In the same append-only heap history, that node still has
the same body. The caller must separately recheck selection and authority.
No address from a different heap or a reclaimed generation is certified. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleHandleReuse
open Publication RulePositions RuleDomains RuleData
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Algorithms.Compression.CompactDag
variable {C Obj : Type} [DecidableEq C]

def handle? (w : World C) (a : Address C) :=
  if a.1 ∈ w.roots.live then follow? w.heap (w.roots.target a.1) a.2 else none

theorem image_exact {w : World C} {s : Store C} (rep : Represents w s) (a : Address C) :
    (handle? w a).bind (fun i => w.values[i]?) = s.read a := by
  obtain ⟨o,p⟩ := a; obtain ⟨live,reads⟩ := rep
  by_cases inside : o ∈ s.live
  · have entry := reads o inside
    simp [World.sees,Roots.read,live,inside] at entry
    simpa [handle?,Store.read,live,inside] using follow_exact w.layout entry p
  · simp [handle?,Store.read,live,inside]

private theorem copy_extends {h h' : Heap} {root dst index : Nat} {p : Path}
    (write : copy? h root p dst = some (h',index)) : ∃ tail, h' = h++tail := by
  induction p generalizing root h' index with
  | nil => unfold copy? at write; split at write <;> cases write; exact ⟨[],by simp⟩
  | cons k ks ih =>
    cases get : h[root]? with
    | none => simp [copy?,get] at write
    | some rec_ => cases rec_ with
      | leaf _ => simp [copy?,get] at write
      | node tag cs =>
        cases child : cs[k]? with
        | none => simp [copy?,get,child] at write
        | some sub =>
          cases prior : copy? h sub ks dst with
          | none => simp [copy?,get,child,prior] at write
          | some res =>
            rcases res with ⟨heap,i⟩
            obtain ⟨t,eq⟩ := ih prior
            simp [copy?,get,child,prior] at write
            refine ⟨t++[.node tag (cs.set k i)],?_⟩
            rw [← write.1,eq,List.append_assoc]

private theorem step_extends {w v : World C} {e : Write C} (fire : Physical w e v) : ∃ extra, v.heap = w.heap++extra := by
  cases e with
  | erase _ => exact ⟨[],by simpa using fire.2.1⟩
  | insert _ _ => obtain ⟨_,extra,_,_,eq,_⟩ := fire; exact ⟨extra,eq⟩
  | put addr t =>
    obtain ⟨o,p⟩ := addr
    obtain ⟨fresh,vs,dst,_,_,rep⟩ := fire
    by_cases inside : o ∈ w.roots.live
    · cases h : copy? (w.heap++fresh) (w.roots.target o) p dst with
      | none => simp [replaceRoot?,inside,h] at rep
      | some res =>
        obtain ⟨heap,i⟩ := res
        obtain ⟨copied,eq⟩ := copy_extends h
        have final : heap = v.heap := (Prod.mk.inj (Option.some.inj (by simpa [replaceRoot?,inside,h] using rep))).1
        exact ⟨fresh++copied,by rw [← final,eq,List.append_assoc]⟩
    · simp [replaceRoot?,inside] at rep

private theorem unfold_append (pre more : Heap) (vs : List Tree) :
    unfoldRecords (pre++more) vs = (unfoldRecords pre vs).bind (unfoldRecords more) := by
  induction pre generalizing vs with
  | nil => rfl
  | cons r rs ih => cases h : resolve vs r <;> simp [unfoldRecords,h,ih]

private theorem unfold_extends (h : Heap) (vs out : List Tree) (ok : unfoldRecords h vs = some out) :
    ∃ tail, out = vs++tail := by
  induction h generalizing vs with
  | nil => cases ok; exact ⟨[],by simp⟩
  | cons r hs ih =>
    cases step : resolve vs r with
    | none => simp [unfoldRecords,step] at ok
    | some v =>
      obtain ⟨tail,eq⟩ := ih (vs++[v]) (by simpa [unfoldRecords,step] using ok)
      exact ⟨v::tail,by simpa [List.append_assoc] using eq⟩

theorem published_prefix {w v : World C} {es : List (Write C)} {can : Write C → Bool} (go : Staged can w es v) :
    ∃ tail, v.values = w.values++tail := by
  have heap : ∃ extra, v.heap = w.heap++extra := by
    induction go with
    | nil => exact ⟨[],by simp⟩
    | cons _ step _ ih =>
      obtain ⟨f,h⟩ := step_extends step; obtain ⟨g,j⟩ := ih
      exact ⟨f++g,by rw [j,h,List.append_assoc]⟩
  obtain ⟨more,eq⟩ := heap
  have known := v.layout.unfolds
  rw [eq,unfold_append,w.layout.unfolds,Option.bind_some] at known
  exact unfold_extends more _ _ known

/-- Only the handle and occurrence checks are needed here. Authority at
another occurrence with the same handle is not an input to the theorem. -/
theorem reuse {w v : World C} {s : Store C} (frames : Codec Obj) (c : Clause Obj) (i : Nat)
    {es : List (Write C)} {can : Write C → Bool} (go : Staged can w es v) (stored : w.values[i]? = some ((clause frames).write c))
    (rep : Represents v s) (a : Address C) (resolveHere : handle? v a = some i) (access : Address C → Bool)
    (authorized : access a = true) : LiveRuleDispatch.read? frames s access a = some c := by
  obtain ⟨tail,values⟩ := published_prefix go
  have keep : v.values[i]? = some ((clause frames).write c) := by
    rw [values,List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).choose,stored]
  have found := image_exact rep a
  exact (LiveRuleDispatch.read_exact ..).mpr ⟨authorized,by simpa [resolveHere,keep] using found.symm⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleHandleReuse
