module

public import Mettapedia.GSLT.Control.LocalStrategyBudget

/-! # Explicit visits, root requests and returns for a local strategy

This is the control protocol of the local-word lowering with the test of
a guard treated as one decision. A pushed frame records the parent, named
field, parent strategy and instruction suffix. Each commit records the
focused redex and its occurrence. All other transitions are silent.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.LocalStrategy.Cursor
open Mettapedia.Machines.Refocusing
variable {T M F E : Type} {l : Language T M F E} {root : M}

inductive Saved (l : Language T M F E) (root : M) : M → Type where
  | nil : Saved l root root
  | push {outer : M} (stack : Saved l root outer) (parent : T) (field : F)
      (rest : List (Item M F)) (x : Place T) (found : l.locate parent field = some x) (inner : M) :
      Saved l root inner

def Saved.frames : {m : M} → Saved l root m → Stack T M F E root m
  | _,.nil => .nil
  | _,.push k _ _ tail x _ _ => k.frames.cons ⟨x.put,tail⟩

inductive State (l : Language T M F E) (root : M) where
  | eval {m} (t : T) (k : Saved l root m)
  | run {m} (t : T) (word : List (Item M F)) (k : Saved l root m)
  | ret {m} (v : T) (k : Saved l root m)
  | request {m} (t : T) (k : Saved l root m)

inductive Step (l : Language T M F E) : State l root → List (T × E) → State l root → Prop where
  | enter {m t} (k : Saved l root m) : Step l (.eval t k) [] (.run t (l.word m t) k)
  | finish {m t} (k : Saved l root m) (value : l.accepts m t = true) : Step l (.run t [] k) [] (.ret t k)
  | visit {m t sub f x} (k : Saved l root m) (tail) (found : l.locate t f = some x) :
      Step l (.run t (.field f sub :: tail) k) [] (.eval x.child (k.push t f tail x found (sub.getD m)))
  | guardYes {m t g f sub} (k : Saved l root m) (tail) (holds : test l t g = some true) :
      Step l (.run t (.guarded g f sub :: tail) k) [] (.run t (.field f sub :: tail) k)
  | guardNo {m t g f sub} (k : Saved l root m) (tail) (holds : test l t g = some false) :
      Step l (.run t (.guarded g f sub :: tail) k) [] (.run t tail k)
  | miss {m t} (k : Saved l root m) (tail) (empty : l.roots t = []) (closed : l.closed t = true) :
      Step l (.run t (.root :: tail) k) [] (.run t tail k)
  | ask {m t e es} (k : Saved l root m) (tail) (present : l.roots t = e :: es) :
      Step l (.run t (.root :: tail) k) [] (.request t k)
  | commit {m t e v} (k : Saved l root m) (answer : (e,v) ∈ l.roots t) :
      Step l (.request t k) [(t,e)] (.eval v k)
  | pop {m parent field x} (k : Saved l root m) (tail) (found : l.locate parent field = some x) (sub v) :
      Step l (.ret v (k.push parent field tail x found sub)) [] (.run (x.put v) tail k)

inductive Walk (l : Language T M F E) : State l root → List (T × E) → State l root → Prop where
  | nil {q} : Walk l q [] q
  | cons {q r s prefix_ tail} (edge : Step l q prefix_ r) (next : Walk l r tail s) : Walk l q (prefix_ ++ tail) s

theorem Walk.append {q r s : State l root} {w z} (first : Walk l q w r) (second : Walk l r z s) :
    Walk l q (w ++ z) s := by
  induction first with
  | nil => exact second
  | cons edge _ ih => simpa [List.append_assoc] using Walk.cons edge (ih second)

def read : State l root → Config T M F E root
  | .eval t k => .search (.eval t k.frames)
  | .run (m := m) t word k => Configuration.dispatch k.frames (Offer.decision m t (inspect l m t word))
  | .ret t k => .search (.ret t k.frames)
  | .request t k => match l.roots t with
      | [] => .blocked k.frames t
      | e :: es => .focus k.frames (t,e,es)

theorem Step.readback {q r : State l root} {w} (edge : Step l q w r) :
    Path l (read q) (w.map Prod.snd) (read r) := by
  cases edge with
  | enter => exact .cons List.mem_cons_self .nil
  | finish k yes =>
    simp only [read,(inspect_iff ..).mpr (Offers.value yes),Offer.decision,Configuration.dispatch]
    exact .nil
  | visit k tail found =>
    simp only [read,(inspect_iff ..).mpr (Offers.child found)]
    exact .nil
  | guardYes k tail yes =>
    simp only [read,inspect,yes]
    exact .nil
  | guardNo k tail no =>
    simp only [read,inspect,no]
    exact .nil
  | miss k tail empty closed =>
    simp only [read,inspect,empty,closed,ite_true]
    exact .nil
  | ask k tail present =>
    simp only [read,(inspect_iff ..).mpr (Offers.fire present),present,Offer.decision,Configuration.dispatch]
    exact .nil
  | @commit m t e v k answer =>
    cases found : l.roots t with
    | nil => simp [found] at answer
    | cons hd tl =>
      simp only [found] at answer
      simp only [read,found]
      exact .cons (r := .attempt k.frames (t,hd,tl) (e,v)) (List.mem_map_of_mem answer)
        (.cons (r := .search (.eval v k.frames)) List.mem_cons_self .nil)
  | pop => exact .cons List.mem_cons_self .nil

theorem Walk.readback {q r : State l root} {w} (p : Walk l q w r) :
    Path l (read q) (w.map Prod.snd) (read r) := by
  induction p with
  | nil => exact .nil
  | cons edge _ ih => simpa only [List.map_append] using edge.readback.append ih

private inductive Delivery (l : Language T M F E) {m} (t : T) (k : Saved l root m) (q : State l root) :
    Offer T M F E → Prop where
  | value (hit : Walk l q [] (.ret t k)) : Delivery l t k q .value
  | request {e es} (hit : Walk l q [] (.request t k)) (roots : l.roots t = e :: es) : Delivery l t k q (.root e es)
  | visit {sub x rest} (f : F) (found : l.locate t f = some x)
      (hit : Walk l q [] (.eval x.child (k.push t f rest x found sub))) : Delivery l t k q (.child sub x rest)
  | stuck : Delivery l t k q .stuck
  | pending : Delivery l t k q .pending

private theorem Delivery.before {m t} {k : Saved l root m} {q r o} (hit : Delivery l t k r o) (step : Step l q [] r) :
    Delivery l t k q o := by
  cases hit with
  | value w => exact .value (.cons step w)
  | request w yes => exact .request (.cons step w) yes
  | visit f yes w => exact .visit f yes (.cons step w)
  | stuck => exact .stuck
  | pending => exact .pending

private theorem expose {m t word o} (decision : Offers l m t word o) (k : Saved l root m) :
    Delivery l t k (.run t word k) o := by
  induction decision with
  | value yes => exact .value (.cons (.finish k yes) .nil)
  | stuck | missing | guardFieldMissing | guardMissing => exact .stuck
  | wait => exact .pending
  | child found => exact .visit _ found (.cons (.visit k _ found) .nil)
  | guardHit yes found => exact .visit _ found (.cons (.guardYes k _ yes) (.cons (.visit k _ found) .nil))
  | guardSkip no _ ih => exact ih.before (.guardNo k _ no)
  | fire yes => exact .request (.cons (.ask k _ yes) .nil) yes
  | pass empty closed _ ih => exact ih.before (.miss k _ empty closed)

theorem realize {m t word w v} (ev : Evaluates l m t word w v) {root : M} (k : Saved l root m) :
    ∃ log, Walk l (.run t word k) log (.ret v k) ∧ log.map Prod.snd = w := by
  induction ev generalizing root with
  | value chosen =>
    cases expose chosen k with | value hit => exact ⟨[],hit,rfl⟩
  | contract chosen member _ ih =>
    cases expose chosen k with
    | request hit roots =>
      obtain ⟨z,tail,rfl⟩ := ih k
      exact ⟨_,hit.append (.cons (.commit k (roots ▸ member)) (.cons (.enter k) tail)),rfl⟩
  | @field m t word sub x rest w v z a chosen _ _ child parent =>
    cases expose chosen k with
    | visit f found hit =>
      let saved := k.push t f rest x found sub
      obtain ⟨u,first,rfl⟩ := child saved
      obtain ⟨y,second,rfl⟩ := parent k
      have ret : Walk l (.ret v saved) y (.ret a k) := .cons (.pop k rest found sub v) second
      exact ⟨_,hit.append (.cons (.enter saved) (first.append ret)),by simp⟩

theorem returns_iff (l : Language T M F E) (m : M) (t v : T) (w : List E) :
    (∃ log, Walk l (.eval t (.nil : Saved l m m)) log (.ret v .nil) ∧ log.map Prod.snd = w) ↔
      Evaluates l m t (l.word m t) w v := by
  constructor
  · rintro ⟨log,path,rfl⟩; exact (machine_iff ..).mp path.readback
  · intro h
    obtain ⟨log,path,rfl⟩ := realize h (.nil : Saved l m m)
    exact ⟨log,.cons (.enter .nil) path,rfl⟩

/-- The budget and physical history are threaded through every return.
A commit records the redex on top of the reverse-chronological log. -/
inductive Execution (l : Language T M F E) : State l root → Nat → List T →
    List (T × E) → State l root → Nat → List T → Prop where
  | nil {q fuel history} : Execution l q fuel history [] q fuel history
  | silent {q r s fuel history w remaining final} (edge : Step l q [] r)
      (tail : Execution l r fuel history w s remaining final) : Execution l q fuel history w s remaining final
  | committed {q r s t e fuel history w remaining final} (edge : Step l q [(t,e)] r)
      (tail : Execution l r fuel (t :: history) w s remaining final) :
      Execution l q (fuel+1) history ((t,e) :: w) s remaining final

theorem Execution.exact {q r : State l root} {fuel history w remaining final} :
    Execution l q fuel history w r remaining final ↔
      Walk l q w r ∧ fuel = remaining + w.length ∧ final = (w.map Prod.fst).reverse ++ history := by
  constructor
  · intro run
    induction run with
    | nil => exact ⟨.nil,by simp,rfl⟩
    | silent step _ ih => exact ⟨.cons step ih.1,ih.2⟩
    | committed step _ ih =>
      exact ⟨.cons step ih.1,by simp [ih.2.1,Nat.add_assoc],by simpa [List.append_assoc] using ih.2.2⟩
  · rintro ⟨walk,spent,stored⟩
    induction walk generalizing fuel history with
    | nil => simp at spent stored; subst_vars; exact .nil
    | @cons q r s first tail edge _ ih =>
      have kinds : first = [] ∨ ∃ t e, first = [(t,e)] := by
        cases edge <;> first | exact Or.inl rfl | exact Or.inr ⟨_,_,rfl⟩
      rcases kinds with rfl | ⟨t,e,rfl⟩
      · exact .silent edge (ih spent stored)
      · simp only [List.singleton_append,List.length_cons] at spent
        cases fuel with
        | zero => omega
        | succ k =>
          exact .committed edge (ih (by omega) (by simpa [List.append_assoc] using stored))

theorem execution_iff (l : Language T M F E) (m : M) (t v : T) (fuel : Nat) (history : List T) (w : List E) :
    (∃ log remaining final, Execution l (.eval t (.nil : Saved l m m)) fuel history log (.ret v .nil) remaining final ∧
      log.map Prod.snd = w) ↔ Evaluates l m t (l.word m t) w v ∧ w.length ≤ fuel := by
  constructor
  · rintro ⟨log,left,_ending,run,rfl⟩
    obtain ⟨walk,spent,_⟩ := Execution.exact.mp run
    exact ⟨(returns_iff ..).mp ⟨_,walk,rfl⟩,by simp [spent]⟩
  · rintro ⟨derived,le⟩
    obtain ⟨log,walk,rfl⟩ := (returns_iff ..).mpr derived
    exact ⟨log,fuel-log.length,_,Execution.exact.mpr ⟨walk,by simp at le; omega,rfl⟩,rfl⟩

end Mettapedia.GSLT.Control.LocalStrategy.Cursor
