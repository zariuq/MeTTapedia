import Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationGrowth

/-! # Memoized abstraction on addressed HOL syntax

The work table is keyed by source address and binder depth. Only source
addresses are traversed. The destination contains template nodes and result
handles. Mathematical readback occurs exclusively in the erased invariants.
-/
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
open Mettapedia.Languages.OpenTheory

def FaithfulTypes (g : Graph) (τ : Id → Ty) : Prop :=
  ∀ i j, i < g.types.size → j < g.types.size → τ i = τ j → i = j

def Closes (src dst : Graph) (name : Name) (ty input depth result : Id) : Prop :=
  ∀ τ κ, FaithfulTypes src τ → ∀ t, TermAt τ κ src input t →
    TermAt τ κ dst result (t.closeFreeAt ⟨name,τ ty⟩ depth)

theorem Closes.later (h : Closes src g name ty i d j) (ext : Extends g g') :
    Closes src g' name ty i d j :=
  fun τ κ faithful t atInput => (h τ κ faithful t atInput).later ext

private theorem closeConst (s : keyAt? src i = some (.const c ct))
    (t : keyAt? dst j = some (.const c ct)) : Closes src dst name ty i d j := by
  intro τ κ _ a atInput
  cases atInput <;> simp_all [DBTerm.closeFreeAt]
  exact .const t

private theorem closeBound (s : keyAt? src i = some (.bound k kt))
    (t : keyAt? dst j = some (.bound k kt)) : Closes src dst name ty i d j := by
  intro τ κ _ a atInput
  cases atInput <;> simp_all [DBTerm.closeFreeAt]
  exact .bound t

private theorem closeHere (s : keyAt? src i = some (.free name ty))
    (t : keyAt? dst j = some (.bound d ty)) : Closes src dst name ty i d j := by
  intro τ κ _ a atInput
  cases atInput <;> simp_all
  exact .bound t

private theorem closeOther (s : keyAt? src i = some (.free other ot))
    (t : keyAt? dst j = some (.free other ot)) (different : ¬(other = name ∧ ot = ty))
    (live : ot < src.types.size) (needle : ty < src.types.size) :
    Closes src dst name ty i d j := by
  intro τ κ faithful a atInput
  have neq : (⟨other,τ ot⟩ : SourceVar) ≠ ⟨name,τ ty⟩ := by
    intro eq
    exact different ⟨congrArg Var.name eq,faithful _ _ live needle (congrArg Var.ty eq)⟩
  cases atInput <;> simp_all
  rw [DBTerm.closeFreeAt_other _ _ _ (by intro eq; exact neq (congrArg Var.name eq).symm (congrArg Var.ty eq).symm)]
  exact .free t

private theorem closeApp (s : keyAt? src i = some (.app f a))
    (t : keyAt? dst j = some (.app f' a'))
    (left : Closes src dst name ty f d f') (right : Closes src dst name ty a d a') :
    Closes src dst name ty i d j := by
  intro τ κ faithful term atInput
  cases atInput <;> simp_all
  simp only [DBTerm.closeFreeAt]
  exact .app t (left τ κ faithful _ (by assumption)) (right τ κ faithful _ (by assumption))

private theorem closeLam (s : keyAt? src i = some (.lam dm b))
    (t : keyAt? dst j = some (.lam dm b')) (body : Closes src dst name ty b (d+1) b') :
    Closes src dst name ty i d j := by
  intro τ κ faithful term atInput
  cases atInput <;> simp_all
  simp only [DBTerm.closeFreeAt]
  exact .lam t (body τ κ faithful _ (by assumption))

/-- The suffix binder is new. All existing inner binder slots remain at
the same position, including when a shared node is reached at two depths. -/
def ClosesIn (src dst : Graph) (name : Name) (ty input depth result : Id) : Prop :=
  ∀ τ κ, FaithfulTypes src τ → ∀ ctx t, ctx.length = depth → Located τ κ src ctx input t →
    Located τ κ dst (ctx ++ [ty]) result (t.closeFreeAt ⟨name,τ ty⟩ depth)

private structure Transformation (src dst : Graph) (name : Name) (ty i d j : Id) : Prop where
  raw : Closes src dst name ty i d j
  located : ClosesIn src dst name ty i d j

private theorem Transformation.later (h : Transformation src dst name ty i d j) (e : Extends dst out) :
    Transformation src out name ty i d j :=
  ⟨h.raw.later e,fun τ κ faithful ctx t len r => (h.located τ κ faithful ctx t len r).later e⟩

private theorem atConst (e : Extends src dst) (s : keyAt? src i = some (.const c ct))
    (t : keyAt? dst j = some (.const c ct)) : Transformation src dst name ty i d j := by
  refine ⟨closeConst s t,?_⟩; intro τ κ _ ctx term _ h
  cases h <;> simp_all [DBTerm.closeFreeAt]
  exact .const t (lt_of_lt_of_le (by assumption) e.types_size_le)

private theorem atBound (s : keyAt? src i = some (.bound k kt))
    (t : keyAt? dst j = some (.bound k kt)) : Transformation src dst name ty i d j := by
  refine ⟨closeBound s t,?_⟩; intro τ κ _ ctx term _ h
  cases h <;> simp_all [DBTerm.closeFreeAt]
  apply Located.bound t
  have slot : ctx[k]? = some kt := by assumption
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp slot
  simpa [List.getElem?_append_left lt] using slot

private theorem atHere (s : keyAt? src i = some (.free name ty))
    (t : keyAt? dst j = some (.bound d ty)) : Transformation src dst name ty i d j := by
  refine ⟨closeHere s t,?_⟩; intro τ κ _ ctx term len h
  cases h <;> simp_all
  exact .bound t (by simp [← len])

private theorem atOther (e : Extends src dst) (s : keyAt? src i = some (.free other ot))
    (t : keyAt? dst j = some (.free other ot)) (different : ¬(other = name ∧ ot = ty))
    (live : ot < src.types.size) (needle : ty < src.types.size) :
    Transformation src dst name ty i d j := by
  refine ⟨closeOther s t different live needle,?_⟩; intro τ κ faithful ctx term _ h
  cases h <;> simp_all
  rw [DBTerm.closeFreeAt_other _ _ _ (by
    intro eq
    exact different (congrArg Var.name eq).symm (faithful _ _ live needle (congrArg Var.ty eq).symm))] 
  exact .free t (lt_of_lt_of_le live e.types_size_le)

private theorem atApp (s : keyAt? src i = some (.app f a))
    (t : keyAt? dst j = some (.app f' a'))
    (left : Transformation src dst name ty f d f') (right : Transformation src dst name ty a d a') :
    Transformation src dst name ty i d j := by
  refine ⟨closeApp s t left.raw right.raw,?_⟩; intro τ κ faithful ctx term len h
  cases h <;> simp_all
  simp only [DBTerm.closeFreeAt]
  exact .app t (left.located τ κ faithful _ _ len (by assumption))
    (right.located τ κ faithful _ _ len (by assumption))

private theorem atLam (e : Extends src dst) (s : keyAt? src i = some (.lam dm b))
    (t : keyAt? dst j = some (.lam dm b')) (child : Transformation src dst name ty b (d+1) b') :
    Transformation src dst name ty i d j := by
  refine ⟨closeLam s t child.raw,?_⟩; intro τ κ faithful ctx term len h
  cases h <;> simp_all
  simp only [DBTerm.closeFreeAt]
  exact .lam t (lt_of_lt_of_le (by assumption) e.types_size_le)
    (child.located τ κ faithful (dm::ctx) _ (by simp [len]) (by assumption))

/-- Source addresses index the table directly. Only depths actually reached
at a source node occupy entries in its local list. -/
private structure Memo where
  rows : Array (List (Nat × Id))
  size : Nat

private def Memo.read (m : Memo) (i depth : Nat) : Option Id :=
  m.rows[i]?.bind (fun cells => cells.lookup depth)

private def Memo.add (m : Memo) (i depth j : Nat) : Memo :=
  ⟨m.rows.modify i ((depth,j) :: ·), m.size+1⟩

private structure Work (src : Graph) (name : Name) (ty : Id) where
  graph : Graph
  fromSource : Extends src graph
  interned : Interns src graph
  memo : Memo
  valid {i d j : Nat} : memo.read i d = some j → Transformation src graph name ty i d j

private def Work.grow (s : Work src name ty) (out : Graph) (ext : Extends s.graph out) (wrote : Interns s.graph out) :
    Work src name ty :=
  ⟨out,s.fromSource.trans ext,s.interned.trans wrote,s.memo,fun h => (s.valid h).later ext⟩

private def Work.record (s : Work src name ty) (i d j : Id)
    (ok : Transformation src s.graph name ty i d j) : Work src name ty where
  graph := s.graph
  fromSource := s.fromSource
  interned := s.interned
  memo := s.memo.add i d j
  valid := by
    intro p q id hit
    by_cases same : i = p
    · subst p
      cases row : s.memo.rows[i]? with
      | none => simp [Memo.add,Memo.read,Array.getElem?_modify,row] at hit
      | some cells =>
        by_cases depth : q = d
        · subst q
          have eq : j = id := by simpa [Memo.add,Memo.read,Array.getElem?_modify,row] using hit
          exact eq ▸ ok
        · apply s.valid
          have distinct : (q == d) = false := beq_eq_false_iff_ne.mpr depth
          simpa [Memo.add,Memo.read,Array.getElem?_modify,row,List.lookup_cons,distinct] using hit
    · apply s.valid
      simpa [Memo.add,Memo.read,Array.getElem?_modify,same] using hit

private structure Visit (before : Work src name ty) (i d : Id) where
  state : Work src name ty
  grows : Extends before.graph state.graph
  id : Id
  ok : Transformation src state.graph name ty i d id

private def done (s : Work src name ty) (i d j : Id) (ok : Transformation src s.graph name ty i d j) :
    Visit s i d := ⟨s.record i d j ok,.refl _,j,ok⟩

private def Visit.prepend {s : Work src name ty} (v : Visit s i d) (before : Work src name ty) (e : Extends before.graph s.graph) :
    Visit before i d := ⟨v.state,e.trans v.grows,v.id,v.ok⟩

private def walk (src : Graph) (name : Name) (ty : Id) (needle : ty < src.types.size) :
    (fuel : Nat) → (s : Work src name ty) → (i d : Id) → Option (Visit s i d)
  | 0, _, _, _ => none
  | fuel+1,s,i,d => do
    if hit : (s.memo.read i d).isSome then
      let j := (s.memo.read i d).get hit
      return ⟨s,.refl _,j,s.valid (Option.some_get hit).symm⟩
    match r : src.terms[i]? with
    | none => none
    | some n => do
      have read : keyAt? src i = some n.key := by simp [keyAt?,r]
      match k : n.key with
      | .const c ct =>
        have atSrc := read.trans (congrArg some k)
        return done s i d i (atConst s.fromSource atSrc (s.fromSource.key atSrc))
      | .bound b bt =>
        have atSrc := read.trans (congrArg some k)
        return done s i d i (atBound atSrc (s.fromSource.key atSrc))
      | .free other ot =>
        have atSrc := read.trans (congrArg some k)
        if same : other = name ∧ ot = ty then
          let node : TermNode := ⟨.bound d ty,ty,d+1⟩
          let p := putNode s.graph node
          let next := s.grow p.1 (putNode_extends ..) (.termRow .refl node)
          have ok := atHere (atSrc.trans (by rw [same.1,same.2])) (putNode_key s.graph node)
          return (done next i d p.2 ok).prepend s (putNode_extends ..)
        else
          if live : ot < src.types.size then
            return done s i d i (atOther s.fromSource atSrc (s.fromSource.key atSrc) same live needle)
          else none
      | .app f a =>
        let left ← walk src name ty needle fuel s f d
        let right ← walk src name ty needle fuel left.state a d
        let some f' := right.state.graph.terms[left.id]? | none
        let some a' := right.state.graph.terms[right.id]? | none
        let node : TermNode := ⟨.app left.id right.id,n.ty,max f'.need a'.need⟩
        let p := putNode right.state.graph node
        let ext := putNode_extends right.state.graph node
        let next := right.state.grow p.1 ext (.termRow .refl node)
        have ok := atApp (read.trans (congrArg some k)) (putNode_key _ node)
          (left.ok.later (right.grows.trans ext)) (right.ok.later ext)
        return (done next i d p.2 ok).prepend s (left.grows.trans (right.grows.trans ext))
      | .lam dm b =>
        let child ← walk src name ty needle fuel s b (d+1)
        let some b' := child.state.graph.terms[child.id]? | none
        let node : TermNode := ⟨.lam dm child.id,n.ty,b'.need-1⟩
        let p := putNode child.state.graph node
        let ext := putNode_extends child.state.graph node
        let next := child.state.grow p.1 ext (.termRow .refl node)
        have ok := atLam (child.state.fromSource.trans ext) (read.trans (congrArg some k)) (putNode_key _ node) (child.ok.later ext)
        return (done next i d p.2 ok).prepend s (child.grows.trans ext)

private def beginWork (src : Graph) (name : Name) (ty : Id) : Work src name ty :=
  ⟨src,.refl _,.refl,⟨Array.replicate src.terms.size [],0⟩,by
    intro i d j hit
    by_cases found : i < src.terms.size <;> simp [Memo.read,found] at hit⟩

structure ClosedBody (g : Graph) (name : Name) (ty body : Id) where
  graph : Graph
  root : Id
  visited : Nat
  extendsGraph : Extends g graph
  interned : Interns g graph
  correct : Closes g graph name ty body 0 root
  located : ClosesIn g graph name ty body 0 root

def closeBody (g : Graph) (name : Name) (ty body : Id) : Option (ClosedBody g name ty body) := do
  if live : ty < g.types.size then
    let v ← walk g name ty live (g.terms.size+1) (beginWork g name ty) body 0
    return ⟨v.state.graph,v.id,v.state.memo.size,v.state.fromSource,v.state.interned,v.ok.raw,v.ok.located⟩
  else none

/-- HOL abstraction requires a closed operand. Open scope assembly uses absUse. -/
def «abstract» (g : Graph) (name : Name) (ty body : Id) : Option (Graph × Id) := do
  guard (closedB g body)
  let v ← closeBody g name ty body
  lambdaCode v.graph ty v.root

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
