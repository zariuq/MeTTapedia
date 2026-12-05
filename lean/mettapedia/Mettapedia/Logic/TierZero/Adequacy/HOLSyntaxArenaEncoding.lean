import Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArenaSemantics

/-! # Emitting ordinary HOL syntax into a checked arena

Every emitted edge carries its source address. The compiler constructs rows
against a growing verified prefix, including the scope which disambiguates a
de Bruijn term. Arbitrary initial caches may be extended.
-/

namespace Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArena
open Mettapedia.Languages.OpenTheory

theorem replayFrom_append (cache : Cache) (xs ys : List Row) :
    replayFrom cache (xs ++ ys) = (replayFrom cache xs).bind (fun c => replayFrom c ys) := by
  induction xs generalizing cache with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append,replayFrom]
    cases step cache r <;> simp [ih]

structure Growth (start : Cache) where
  rows : List Row
  target : Cache
  run : replayFrom start rows = some target
  size_le : start.size ≤ target.size
  retains {i : Nat} {v : Value} (had : start[i]? = some v) : target[i]? = some v

def Growth.stay (s : Cache) : Growth s := ⟨[],s,rfl,le_refl _,id⟩

def Growth.next (g : Growth s) (h : Growth g.target) : Growth s where
  rows := g.rows ++ h.rows
  target := h.target
  run := by rw [replayFrom_append,g.run]; exact h.run
  size_le := le_trans g.size_le h.size_le
  retains := fun had => h.retains (g.retains had)

structure Ref (s : Cache) (v : Value) where
  id : Nat
  found : s[id]? = some v

def Ref.later (r : Ref s v) (g : Growth s) : Ref g.target v := ⟨r.id,g.retains r.found⟩

structure Emitted (s : Cache) (v : Value) where
  growth : Growth s
  root : Ref growth.target v

def Emitted.after (g : Growth s) (e : Emitted g.target v) : Emitted s v := ⟨g.next e.growth,e.root⟩

inductive Ports (s : Cache) : List Value → Type where
  | nil : Ports s []
  | cons (r : Ref s v) (rest : Ports s vs) : Ports s (v::vs)

namespace Ports

def ids : Ports s vs → List Nat
  | .nil => []
  | .cons r rest => r.id :: ids rest

def later (g : Growth s) : Ports s vs → Ports g.target vs
  | .nil => .nil
  | .cons r rest => .cons (r.later g) (later g rest)

theorem selected (ps : Ports s vs) : Select s.toList ps.ids vs := by
  induction ps with
  | nil => constructor
  | cons r _ ih => exact .cons (by simpa using r.found) ih

end Ports

def emit (s : Cache) (h : Head) (inputs : Ports s vs) (v : Value)
    (form : Forms s.size h vs v) : Emitted s v :=
  let row : Row := ⟨h,inputs.ids⟩
  have stepOK : step s row = some v := (step_iff ..).mpr
    ⟨vs,inputs.selected, (Reading.iff_means ..).mp ((forms_iff ..).mpr form)⟩
  let g : Growth s := {
    rows := [row], target := s.push v, run := by simp [replayFrom,stepOK]
    size_le := by simp
    retains := by
      intro i w hw
      obtain ⟨hi,eq⟩ := Array.getElem?_eq_some_iff.mp hw
      simpa [eq] using (Array.getElem?_push_lt (x := v) hi) }
  ⟨g,⟨s.size,Array.getElem?_push_size⟩⟩

/-- The host may propose any address, including one from a stale index. -/
abbrev Finder := Cache → Value → Option Nat

local instance : DecidableEq Ty := fun a b =>
  decidable_of_iff (Ty.same a b = true) (Ty.same_eq_true_iff a b)

private def sameSyntax : Value → Value → Bool
  | .ty a, .ty b => Ty.same a b
  | .term s t, .term u a => decide (s = u) && DBTerm.same t a
  | _, _ => false

private theorem sameSyntax_sound (a b : Value) (ok : sameSyntax a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [sameSyntax]

/-- The baseline finder does a structural scan. A space index may be supplied
through the same interface; every reported hit passes the same check. -/
def scan (s : Cache) (v : Value) : Option Nat := s.findIdx? (sameSyntax v)

def validateHit (find : Finder) (s : Cache) (expected : Value) : Option (Ref s expected) := do
  let i ← find s expected
  match found : s[i]? with
  | none => none
  | some v => if h : sameSyntax expected v then
      some ⟨i,found.trans (congrArg some (sameSyntax_sound _ _ h).symm)⟩ else none

private def cached (find : Finder) (s : Cache) (v : Value) (miss : Unit → Emitted s v) :
    Emitted s v :=
  match validateHit find s v with
  | some r => ⟨Growth.stay s,r⟩
  | none => miss ()

structure Arguments (s : Cache) (ts : List Ty) where
  growth : Growth s
  inputs : Ports growth.target (ts.map Value.ty)

mutual
  def emitType (s : Cache) (t : Ty) (find : Finder := scan) : Emitted s (.ty t) :=
    cached find s (.ty t) fun _ => match t with
    | .var n => emit s (.tyVar n) .nil _ rfl
    | .op o args =>
      let sym := emit s (.opSymbol o) .nil (.op o) rfl
      let as := emitTypes sym.growth.target args find
      let refs := Ports.cons (sym.root.later as.growth) as.inputs
      let node := emit as.growth.target .tyApp refs (.ty (.op o args)) ⟨args,rfl,rfl⟩
      node.after (sym.growth.next as.growth)
  termination_by sizeOf t

  def emitTypes (s : Cache) (ts : List Ty) (find : Finder := scan) : Arguments s ts :=
    match ts with
    | [] => ⟨Growth.stay s, .nil⟩
    | t :: ts =>
      let first := emitType s t find
      let rest := emitTypes first.growth.target ts find
      ⟨first.growth.next rest.growth,.cons (first.root.later rest.growth) rest.inputs⟩
  termination_by sizeOf ts
end

structure BinderScope (s : Cache) (Γ : Scope) extends Ref s (.scope Γ) where
  distinct : (Γ.map Prod.fst).Nodup
  earlier (i) (inScope : i ∈ Γ.map Prod.fst) : i < s.size

def BinderScope.later (r : BinderScope s Γ) (g : Growth s) : BinderScope g.target Γ where
  toRef := r.toRef.later g
  distinct := r.distinct
  earlier i h := lt_of_lt_of_le (r.earlier i h) g.size_le

private theorem index_at (scope : BinderScope s Γ) (i : Nat) (bound : i < Γ.length) :
    (Γ.map Prod.fst).idxOf? Γ[i].1 = some i := by
  have len : i < (Γ.map Prod.fst).length := by simpa using bound
  apply List.idxOf?_eq_some_iff.mpr ⟨len, by simp, ?_⟩
  intro j hj
  have earlier : j < (Γ.map Prod.fst).length := lt_trans hj len
  have neq : (Γ.map Prod.fst)[j] ≠ (Γ.map Prod.fst)[i] :=
    scope.distinct.rel_getElem_of_lt earlier len hj
  have read : (Γ.map Prod.fst)[i] = Γ[i].1 := @List.getElem_map _ _ Prod.fst Γ i len
  exact fun eq => neq (eq.trans read.symm)

private def childScope (scope : BinderScope s Γ) (domain : Ref s (.ty t)) :
    (g : Growth s) × BinderScope g.target ((s.size,t)::Γ) :=
  let e := emit s .binder (.cons scope.toRef (.cons domain .nil)) _ rfl
  ⟨e.growth,{
    toRef := e.root
    distinct := by
      simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun h => (Nat.lt_irrefl _ (scope.earlier _ h)),scope.distinct⟩
    earlier := by
      intro i hi
      simp only [List.map_cons, List.mem_cons] at hi
      change i < (s.push _).size
      rw [Array.size_push]
      rcases hi with rfl | hi
      · omega
      · exact Nat.lt_succ_of_lt (scope.earlier i hi) }⟩

private theorem app_typed {s : Scope} {f x : DBTerm}
    (ok : ((DBTerm.app f x).inferType (s.map Prod.snd)).isSome) :
    (f.inferType (s.map Prod.snd)).isSome ∧ (x.inferType (s.map Prod.snd)).isSome := by
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨_,hf,hx⟩ := DBTerm.inferType_app_eq_some_iff.mp h
  simp [hf,hx]

private theorem abs_typed {s : Scope} {d : Ty} {b : DBTerm}
    (ok : ((DBTerm.abs d b).inferType (s.map Prod.snd)).isSome) :
    (b.inferType (d :: s.map Prod.snd)).isSome := by
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨_,hb,_⟩ := DBTerm.inferType_abs_eq_some_iff.mp h
  simp [hb]

def emitTerm (cache : Cache) (scope : BinderScope cache Γ) (t : DBTerm)
    (typed : (t.inferType (Γ.map Prod.snd)).isSome) (find : Finder := scan) : Emitted cache (.term Γ t) :=
  cached find cache (.term Γ t) fun _ => match t with
  | .const c annotation =>
    let ty := emitType cache annotation find
    let sym := emit ty.growth.target (.constSymbol c) .nil (.const c) rfl
    let both := ty.growth.next sym.growth
    let ps := Ports.cons (scope.toRef.later both) (.cons sym.root (.cons (ty.root.later sym.growth) .nil))
    (emit both.target .constant ps _ rfl).after both
  | .free var =>
    let ty := emitType cache var.ty find
    let ps := Ports.cons (scope.toRef.later ty.growth) (.cons ty.root .nil)
    (emit ty.growth.target (.free var.name) ps _ rfl).after ty.growth
  | .bound i =>
    have bound : i < Γ.length := by simpa [DBTerm.inferType] using typed
    let addr := Γ[i].1
    emit cache (.bound addr) (.cons scope.toRef .nil) _ ⟨i,index_at scope i bound,rfl⟩
  | .app f x =>
    let good := app_typed typed
    let fn := emitTerm cache scope f good.1 find
    let arg := emitTerm fn.growth.target (scope.later fn.growth) x good.2 find
    let both := fn.growth.next arg.growth
    let ps := Ports.cons (fn.root.later arg.growth) (.cons arg.root .nil)
    (emit both.target .app ps _ ⟨rfl,Option.isSome_iff_exists.mp typed,rfl⟩).after both
  | .abs d body =>
    let ty := emitType cache d find
    let child := childScope (scope.later ty.growth) ty.root
    let sub := emitTerm child.1.target child.2 body (by simpa using abs_typed typed) find
    let all := (ty.growth.next child.1).next sub.growth
    let ps := Ports.cons (child.2.toRef.later sub.growth) (.cons sub.root .nil)
    (emit all.target .abs ps _ ⟨rfl,Option.isSome_iff_exists.mp typed,rfl⟩).after all
termination_by sizeOf t

/-- Encode any checked closed HOL term with a root whose exact syntax is known. -/
def encodeClosed (s : Cache) (t : CanonicalTerm) (find : Finder := scan) : Emitted s (.term [] t.term) :=
  cached find s (.term [] t.term) fun _ =>
    let root := emit s .rootScope .nil (.scope []) rfl
    let scope : BinderScope root.growth.target [] := ⟨root.root,by simp,by simp⟩
    (emitTerm root.growth.target scope t.term (by simp [t.checked]) find).after root.growth

theorem read_encoded_type (s : Cache) (t : Ty) (find : Finder := scan) :
    let e := emitType s t find
    readTy e.growth.target e.root.id = some t := by
  simp [readTy, (emitType s t find).root.found]

theorem read_encoded_closed (s : Cache) (t : CanonicalTerm) (find : Finder := scan) :
    let e := encodeClosed s t find
    readClosed e.growth.target e.root.id = some t := by
  simp [readClosed, (encodeClosed s t find).root.found]

theorem encoded_closed_roundtrip (t : CanonicalTerm) (find : Finder := scan) :
    let e := encodeClosed #[] t find
    (replay e.growth.rows).bind (fun c => readClosed c e.root.id) = some t := by
  simp only [replay,(encodeClosed #[] t find).growth.run,Option.bind_some,read_encoded_closed]

end Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArena
