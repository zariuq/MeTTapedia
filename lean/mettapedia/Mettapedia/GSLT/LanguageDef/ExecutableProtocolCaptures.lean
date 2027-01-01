module

public import Mettapedia.GSLT.LanguageDef.ExecutableProtocolResources
public import Mathlib.Logic.Relation

/-!
# Borrowed contexts in resource-indexed protocols

A live resource may require other live resources. No captured authority
can leave while it is needed, and a scoped resource cannot itself be
transferred. The additional tests below are necessary and sufficient for
closure at every program position of an admitted body. The argument
ranges over both replies, even if a particular host gives only one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ExecutableProtocol.Capture

abbrev Needs := String → List String
variable (needs : Needs)

/-- A permanent function may have no captures. A particular invocation
of that same code may require several resources. -/
def Closed (live : List String) : Prop :=
  ∀ x ∈ live, ∀ y ∈ needs x, y ∈ live

theorem transitively {live : List String} (safe : Closed needs live) {x y : String}
    (here : x ∈ live) (path : Relation.TransGen (fun a b => b ∈ needs a) x y) :
    y ∈ live := by
  induction path with
  | single e => exact safe _ here _ e
  | tail _ e ih => exact safe _ ih _ e

/-- Test local prerequisites at the two kinds of resource transition.
The original protocol rules still check freshness, linearity, facts and
effects. -/
def unheld (live : List String) (x : String) : Bool :=
  live.all fun y => !(needs y).contains x

def check : List String → Body → Bool
  | _, .ret _ => true
  | s, .call _ yes no => check s yes && check s no
  | s, .acquire x yes no =>
    (needs x).all s.contains && check (x :: s) yes && check s no
  | s, .release x rest => unheld needs s x && check (s.erase x) rest
  | s, .transfer x rest => (needs x).isEmpty && unheld needs s x && check (s.erase x) rest

/-- Semantic invariant on every reachable prefix, including a prefix
which has no further reply. A transfer publishes an independent resource. -/
def Safe : List String → Body → Prop
  | s, .ret _ => Closed needs s
  | s, .call _ yes no => Closed needs s ∧ Safe s yes ∧ Safe s no
  | s, .acquire x yes no => Closed needs s ∧ Safe (x :: s) yes ∧ Safe s no
  | s, .release x rest => Closed needs s ∧ Safe (s.erase x) rest
  | s, .transfer x rest => Closed needs s ∧ needs x = [] ∧ Safe (s.erase x) rest

theorem Safe.closed {s : List String} {body : Body} (h : Safe needs s body) :
    Closed needs s := by
  cases body <;> simp only [Safe] at h <;> tauto

variable (proper : ∀ x, x ∉ needs x)
include proper

theorem add_iff {s : List String} (ok : Closed needs s) (x : String) :
    Closed needs (x :: s) ↔ (needs x).all s.contains = true := by
  simp only [List.all_eq_true, List.contains_iff_mem]
  constructor
  · intro h y mem
    rcases List.mem_cons.mp (h x (by simp) y mem) with rfl | old
    · exact (proper _ mem).elim
    · exact old
  · intro holds y mem z dep
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact holds z dep
    · exact ok y old z dep

theorem drop_iff {s : List String} (ok : Closed needs s) (uniq : s.Nodup) (x : String) :
    Closed needs (s.erase x) ↔ unheld needs s x = true := by
  simp only [unheld, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  constructor
  · intro h y mem dep
    by_cases eq : y = x
    · subst y; exact proper x dep
    · exact (uniq.mem_erase_iff.mp
        (h y (uniq.mem_erase_iff.mpr ⟨eq,mem⟩) x dep)).1 rfl
  · intro h y mem z dep
    have old := List.mem_of_mem_erase mem
    refine uniq.mem_erase_iff.mpr ⟨?_,ok y old z dep⟩
    rintro rfl
    exact h y old dep

/-- Ordinary protocol admission supplies the linearity premise. No branch
depends on explicit enumeration of complete reply strings. -/
theorem check_iff (p : Resources.BoundPlan) (c : Context) (b : Body)
    (admitBody : Resources.checkBody p c b = true) (unique : c.owned.Nodup) :
    (Closed needs c.owned ∧ check needs c.owned b = true) ↔ Safe needs c.owned b := by
  induction b generalizing c with
  | ret => simp [check, Safe]
  | call id yes no iy ino =>
    rw [Resources.checkBody] at admitBody
    split at admitBody
    · contradiction
    next hook _ =>
      simp only [Bool.and_eq_true] at admitBody
      have hy := iy _ admitBody.1.2 unique
      have hn := ino _ admitBody.2 unique
      simp only [Safe, check, Resources.callContext, Bool.and_eq_true] at *
      exact ⟨fun ⟨old,y,n⟩ => ⟨old,hy.mp ⟨old,y⟩,hn.mp ⟨old,n⟩⟩,
             fun ⟨old,y,n⟩ => ⟨old,(hy.mpr y).2,(hn.mpr n).2⟩⟩
  | acquire id yes no iy ino =>
    rw [Resources.checkBody] at admitBody
    split at admitBody
    · contradiction
    next resource _ =>
      simp only [Bool.and_eq_true] at admitBody
      have fresh : id ∉ c.owned := by simpa using admitBody.1.1.1
      have hy := iy _ admitBody.1.2 (by simpa [acquireContext] using And.intro fresh unique)
      have hn := ino _ admitBody.2 (by simpa [acquireContext] using unique)
      simp only [acquireContext, ↓reduceIte, Bool.false_eq_true] at hy hn
      simp only [Safe, check, Bool.and_eq_true]
      constructor
      · rintro ⟨old,⟨captures,y⟩,n⟩
        exact ⟨old,hy.mp ⟨(add_iff needs proper old id).mpr captures,y⟩,hn.mp ⟨old,n⟩⟩
      · rintro ⟨old,y,n⟩
        obtain ⟨owned,yesOK⟩ := hy.mpr y
        exact ⟨old,⟨(add_iff needs proper old id).mp owned,yesOK⟩,(hn.mpr n).2⟩
  | release id rest ih =>
    rw [Resources.checkBody] at admitBody
    simp only [Bool.and_eq_true] at admitBody
    have next := ih _ admitBody.2 (unique.erase id)
    simp only [disposeContext] at next
    simp only [Safe, check, Bool.and_eq_true, ← next]
    exact and_congr_right fun old => and_congr_left fun _ => (drop_iff needs proper old unique id).symm
  | transfer id rest ih =>
    rw [Resources.checkBody] at admitBody
    split at admitBody
    · contradiction
    next resource _ =>
      simp only [Bool.and_eq_true] at admitBody
      have next := ih _ admitBody.2 (unique.erase id)
      simp only [transferContext] at next
      simp only [Safe, check, Bool.and_eq_true, ← next, List.isEmpty_iff]
      exact and_congr_right fun old => by
        rw [and_assoc, drop_iff needs proper old unique id]

omit proper in
theorem entry_closed {s : List String} (fresh : ∀ x ∈ s, needs x = []) : Closed needs s := by
  intro x hx y dep
  rw [fresh x hx] at dep
  cases dep

namespace Controls
def exampleNeeds : Needs
  | "reader" => ["arena"]
  | "observer" => ["reader", "budget"]
  | _ => []

def leave (answer : Outcome) : Body :=
  .release "arena" (.release "budget" (.ret answer))

omit proper in
theorem nested_borrows :
    check exampleNeeds ["arena","budget"]
      (.acquire "reader"
        (.acquire "observer" (.release "observer" (.release "reader" (leave .done)))
          (.release "reader" (leave .raised))) (leave .raised)) = true ∧
    check exampleNeeds ["arena","budget","reader","observer"]
      (.release "reader" (.ret .done)) = false ∧
    check exampleNeeds ["arena","budget","reader","observer"]
      (.transfer "observer" (.ret .done)) = false ∧
    check exampleNeeds ["arena","reader"]
      (.acquire "observer" (.ret .done) (.ret .raised)) = false := by
  decide +kernel

end Controls
end Mettapedia.GSLT.LanguageDef.ExecutableProtocol.Capture
