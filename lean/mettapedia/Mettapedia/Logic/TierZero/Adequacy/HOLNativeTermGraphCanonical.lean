module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphSemantics

/-! # Canonical IDs, relative to a receiving signature and binder context

Physical addresses need to be canonical before exact ID comparison reflects
syntactic equality. For open terms the comparison also fixes the enclosing
binder context; a bare bound index cannot identify an occurrence in a sibling.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
open Mettapedia.Languages.OpenTheory

structure Canonical (g : Graph) : Prop where
  types : g.types.toList.Nodup
  terms : (g.terms.toList.map TermNode.key).Nodup

def TypeOrder (g : Graph) : Prop :=
  ∀ (i op : Id) (args : List Id), g.types[i]? = some (.op op args) → ∀ j ∈ args, j < i

def TypeModel (g : Graph) (operators : Id → TypeOp) (τ : Id → Ty) : Prop :=
  ∀ i key, g.types[i]? = some key → τ i = match key with
    | .var n => .var n
    | .op sym args => .op (operators sym) (args.map τ)

/-- The mathematical forest exists for every chronological type table. It
provides a reference model and is never called by the native operations. -/
def interpretType (g : Graph) (older : TypeOrder g) (operators : Id → TypeOp) (i : Id) : Ty :=
  match _found : g.types[i]? with
  | none => .var (Name.global "")
  | some (.var n) => .var n
  | some (.op c xs) =>
    .op (operators c) (xs.attach.map (fun x => interpretType g older operators x.val))
termination_by i
decreasing_by exact older i c xs _found _ x.property

theorem interpretType_model (g : Graph) (older : TypeOrder g) (operators : Id → TypeOp) :
    TypeModel g operators (interpretType g older operators) := by
  intro i key found
  rw [interpretType.eq_def]
  split <;> simp_all <;> subst key <;> rfl

theorem internBy_nodup [DecidableEq β] (key : α → β) (rows : Array α) (x : α)
    (clean : (rows.toList.map key).Nodup) : ((internBy key rows x).1.toList.map key).Nodup := by
  unfold internBy
  split
  · exact clean
  · rename_i unused
    have absent : key x ∉ rows.toList.map key := by
      intro contains
      obtain ⟨y,mem,eq⟩ := List.mem_map.mp contains
      have impossible := (Array.findIdx?_eq_none_iff.mp unused) y (by simpa using mem)
      simp [eq] at impossible
    simpa [List.nodup_append,clean] using And.intro clean absent

theorem Canonical.putType (h : Canonical g) (k : TyKey) : Canonical (HOLNativeTermGraph.putType g k).1 := by
  refine ⟨?_,h.terms⟩
  simpa [HOLNativeTermGraph.putType,intern] using internBy_nodup id g.types k (by simpa using h.types)

theorem Canonical.putNode (h : Canonical g) (n : TermNode) : Canonical (HOLNativeTermGraph.putNode g n).1 :=
  ⟨h.types,internBy_nodup TermNode.key g.terms n h.terms⟩

private theorem index_unique {α : Type} (rows : List α) (clean : rows.Nodup)
    {i j : Nat} {x : α} (left : rows[i]? = some x) (right : rows[j]? = some x) : i = j := by
  obtain ⟨li,leq⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨rj,req⟩ := List.getElem?_eq_some_iff.mp right
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (clean.rel_getElem_of_lt li rj lt (leq.trans req.symm))
  · exact eq
  · exact False.elim (clean.rel_getElem_of_lt rj li gt (req.trans leq.symm))

theorem Canonical.key_id (h : Canonical g) (a : keyAt? g i = some k)
    (b : keyAt? g j = some k) : i = j :=
  index_unique (g.terms.toList.map TermNode.key) h.terms (by simpa [keyAt?] using a)
    (by simpa [keyAt?] using b)

private theorem eq_ids (τ : Id → Ty) (xs ys : List Id) (mapped : xs.map τ = ys.map τ)
    (join : ∀ i ∈ xs, ∀ j ∈ ys, τ i = τ j → i = j) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at mapped
    | cons y ys =>
      obtain ⟨a,b⟩ := List.cons.inj mapped
      exact congrArg₂ List.cons (join x (by simp) y (by simp) a)
        (ih ys b (fun i hi j hj => join i (by simp [hi]) j (by simp [hj])))

def UsedOp (g : Graph) (op : Id) : Prop := ∃ (i : Id) (args : List Id), g.types[i]? = some (.op op args)

def UsedConst (g : Graph) (c : Id) : Prop := ∃ i ty, keyAt? g i = some (.const c ty)

def FaithfulOn (used : Id → Prop) (meaning : Id → α) : Prop :=
  ∀ a b, used a → used b → meaning a = meaning b → a = b

theorem TypeModel.injective_on_used (model : TypeModel g operators τ) (clean : Canonical g)
    (older : TypeOrder g) (opFaithful : FaithfulOn (UsedOp g) operators) :
    ∀ i j, i < g.types.size → j < g.types.size → τ i = τ j → i = j := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro j li lj equal
    let ki := g.types[i]
    let kj := g.types[j]
    have ri : g.types[i]? = some ki := Array.getElem?_eq_getElem li
    have rj : g.types[j]? = some kj := Array.getElem?_eq_getElem lj
    have leq := model _ _ ri
    have req := model _ _ rj
    have eq := leq.symm.trans (equal.trans req)
    apply index_unique g.types.toList clean.types (x := ki) (by simpa using ri)
    suffices keys : kj = ki by simpa [keys] using rj
    cases a : ki with
    | var n => cases b : kj <;> simp_all
    | op f xs =>
      cases b : kj with
      | var => simp [a,b] at eq
      | op op ys =>
        simp only [a,b,Ty.op.injEq] at eq
        obtain ⟨sameOp,sameArgs⟩ := eq
        have args := eq_ids τ xs ys sameArgs (fun u hu v hv e =>
          let lu := older i f xs (by simpa [a] using ri) u hu
          let lv := older j op ys (by simpa [b] using rj) v hv
          ih u lu v (lt_trans lu li) (lt_trans lv lj) e)
        have opId := opFaithful f op ⟨i,xs,by simpa [a] using ri⟩ ⟨j,ys,by simpa [b] using rj⟩ sameOp
        simp [opId,args]

theorem TypeModel.injective_on_rows (model : TypeModel g operators τ) (clean : Canonical g)
    (older : TypeOrder g) (opFaithful : Function.Injective operators) :
    ∀ i j, i < g.types.size → j < g.types.size → τ i = τ j → i = j :=
  model.injective_on_used clean older (fun _ _ _ _ eq => opFaithful eq)

/-- A typed occurrence independent of operational construction. For a bound
index its annotated type token must be precisely the token at this depth. -/
inductive Located (τ : Id → Ty) (κ : Id → Const) (g : Graph) :
    List Id → Id → DBTerm → Prop where
  | const (row : keyAt? g i = some (.const c ty)) (live : ty < g.types.size) :
    Located τ κ g ctx i (.const (κ c) (τ ty))
  | free (row : keyAt? g i = some (.free n ty)) (live : ty < g.types.size) :
    Located τ κ g ctx i (.free ⟨n,τ ty⟩)
  | bound (row : keyAt? g i = some (.bound k ty)) (slot : ctx[k]? = some ty) :
    Located τ κ g ctx i (.bound k)
  | app (row : keyAt? g i = some (.app f a)) (fn : Located τ κ g ctx f ft) (arg : Located τ κ g ctx a at') :
    Located τ κ g ctx i (.app ft at')
  | lam (row : keyAt? g i = some (.lam d b)) (live : d < g.types.size)
      (body : Located τ κ g (d::ctx) b bt) : Located τ κ g ctx i (.abs (τ d) bt)

theorem Located.raw (h : Located τ κ g ctx i t) : TermAt τ κ g i t := by
  induction h with
  | const r _ => exact .const r
  | free r _ => exact .free r
  | bound r _ => exact .bound r
  | app r _ _ f a => exact .app r f a
  | lam r _ _ b => exact .lam r b

theorem Located.later (h : Located τ κ g ctx i t) (e : Extends g out) : Located τ κ out ctx i t := by
  induction h with
  | const r bound => exact .const (e.key r) (lt_of_lt_of_le bound e.types_size_le)
  | free r bound => exact .free (e.key r) (lt_of_lt_of_le bound e.types_size_le)
  | bound r slot => exact .bound (e.key r) slot
  | app r _ _ f a => exact .app (e.key r) f a
  | lam r valid _ b => exact .lam (e.key r) (lt_of_lt_of_le valid e.types_size_le) b

theorem Located.canonical_id_of_used (unique : Canonical g)
    (types : ∀ i j, i < g.types.size → j < g.types.size → τ i = τ j → i = j)
    (constants : FaithfulOn (UsedConst g) κ) (left : Located τ κ g ctx i t)
    (right : Located τ κ g ctx j t') (eq : t = t') : i = j := by
  induction left generalizing j t' with
  | const row live =>
    cases right <;> simp only [DBTerm.const.injEq, reduceCtorEq] at eq
    case const live' node =>
      have c := constants _ _ ⟨_,_,row⟩ ⟨_,_,node⟩ eq.1
      have ty := types _ _ live live' eq.2
      exact unique.key_id row (by simpa [c,ty] using node)
  | free row live =>
    cases right <;> simp only [DBTerm.free.injEq,Var.mk.injEq,reduceCtorEq] at eq
    case free live' node =>
      exact unique.key_id row (by simpa [eq.1,types _ _ live live' eq.2] using node)
  | bound row slot =>
    cases right <;> simp only [DBTerm.bound.injEq,reduceCtorEq] at eq
    case bound slot' node =>
      subst_vars
      have same := Option.some.inj (slot.symm.trans slot')
      exact unique.key_id row (by simpa [same] using node)
  | app row fn arg ihf iha =>
    cases right <;> simp only [DBTerm.app.injEq,reduceCtorEq] at eq
    case app fn' arg' node =>
      exact unique.key_id row (by simpa [ihf fn' eq.1,iha arg' eq.2] using node)
  | lam row live body ih =>
    cases right <;> simp only [DBTerm.abs.injEq,reduceCtorEq] at eq
    case lam live' body' node =>
      have same := types _ _ live live' eq.1
      subst_vars
      exact unique.key_id row (by simpa [ih body' eq.2] using node)

theorem Located.canonical_id (unique : Canonical g)
    (types : ∀ i j, i < g.types.size → j < g.types.size → τ i = τ j → i = j)
    (constants : Function.Injective κ) (left : Located τ κ g ctx i t)
    (right : Located τ κ g ctx j t') (eq : t = t') : i = j :=
  left.canonical_id_of_used unique types (fun _ _ _ _ same => constants same) right eq

theorem Located.id_iff (unique : Canonical g)
    (types : ∀ i j, i < g.types.size → j < g.types.size → τ i = τ j → i = j)
    (constants : Function.Injective κ) (a : Located τ κ g ctx i t) (b : Located τ κ g ctx j u) :
    i = j ↔ t = u :=
  ⟨by rintro rfl; exact a.raw.unique b.raw,fun eq => a.canonical_id unique types constants b eq⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
