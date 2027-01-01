module

public import Mettapedia.Languages.Lean.Spec.Expr
public import Lean.Expr

/-!
# From Lean expressions to the syntax of typed conversion

The source has named level parameters and annotated binders. A
declaration supplies the order of its level parameters. A binder
introduces a bound variable in just its body. A local constant or
a metavariable still belongs to the elaborator.

This reading keeps let expressions, projections and both kinds of
literal. Its image is precisely the terms in scope, before typing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source

open _root_.Lean (Name Level)
open Lean4Lean (VLevel)

variable (us : List Name) in
def read : Nat → _root_.Lean.Expr → Option Expr
  | k, .bvar i => if i < k then some (.bvar i) else none
  | _, .fvar _ | _, .mvar _ => none
  | _, .sort u => return .sort (← VLevel.ofLevel us u)
  | _, .const n ls => return .const n (← ls.mapM (VLevel.ofLevel us))
  | k, .app f a => return .app (← read k f) (← read k a)
  | k, .lam _ A b _ => return .lam (← read k A) (← read (k+1) b)
  | k, .forallE _ A b _ => return .forallE (← read k A) (← read (k+1) b)
  | k, .letE _ A v b _ => return .letE (← read k A) (← read k v) (← read (k+1) b)
  | _, .lit value => some (.lit value)
  | k, .mdata _ b => read k b
  | k, .proj n i e => return .proj n i (← read k e)

variable {us : List Name} {k : Nat} {e : _root_.Lean.Expr} {t : Expr}

theorem in_scope (h : read us k e = some t) : t.ClosedN k ∧ t.LevelWF us.length := by
  induction e generalizing k t <;> simp [read,bind] at h
  case bvar => obtain ⟨bound,rfl⟩ := h; exact ⟨bound,trivial⟩
  case sort => obtain ⟨_,level,rfl⟩ := h; exact ⟨trivial,.of_ofLevel level⟩
  case const => obtain ⟨_,levels,rfl⟩ := h; exact ⟨trivial,VLevel.WF.of_mapM_ofLevel levels⟩
  case lit => cases h; exact ⟨trivial,trivial⟩
  case mdata ih => exact ih h
  case proj ih =>
    obtain ⟨_,a,rfl⟩ := h
    have inner := ih a
    exact ⟨inner.1,inner.2⟩
  case letE ihA ihv ihb =>
    obtain ⟨_,a,_,v,_,b,rfl⟩ := h
    obtain ⟨at',au⟩ := ihA a
    obtain ⟨vt,vu⟩ := ihv v
    obtain ⟨bt,bu⟩ := ihb b
    exact ⟨⟨at',vt,bt⟩,au,vu,bu⟩
  all_goals
    rename_i ha hb
    obtain ⟨_,a,_,b,rfl⟩ := h
    obtain ⟨at',au⟩ := ha a
    obtain ⟨bt,bu⟩ := hb b
    exact ⟨⟨at',bt⟩,au,bu⟩

theorem level_source (unique : us.Nodup) {l : VLevel} (wf : l.WF us.length) :
    ∃ raw : Level, VLevel.ofLevel us raw = some l := by
  induction l with
  | zero => exact ⟨.zero,rfl⟩
  | param i =>
    have inside : i < us.length := wf
    exact ⟨.param us[i],by simp [VLevel.ofLevel,unique.idxOf_getElem i inside,inside]⟩
  | succ a ih =>
    obtain ⟨x,h⟩ := ih wf
    exact ⟨.succ x,by simp [VLevel.ofLevel,h]⟩
  | max a b ih jk =>
    obtain ⟨x,h⟩ := ih wf.1
    obtain ⟨y,g⟩ := jk wf.2
    exact ⟨.max x y,by simp [VLevel.ofLevel,h,g]⟩
  | imax a b ih jk =>
    obtain ⟨x,h⟩ := ih wf.1
    obtain ⟨y,g⟩ := jk wf.2
    exact ⟨.imax x y,by simp [VLevel.ofLevel,h,g]⟩

theorem levels_source (unique : us.Nodup) {ls : List VLevel} (wf : ∀ l ∈ ls, l.WF us.length) :
    ∃ raw : List Level, raw.mapM (VLevel.ofLevel us) = some ls := by
  induction ls with
  | nil => exact ⟨[],rfl⟩
  | cons l ls ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp wf
    obtain ⟨x,h⟩ := level_source unique a
    obtain ⟨xs,g⟩ := ih b
    exact ⟨x :: xs,by simp [List.mapM_cons,h,g]⟩

theorem range (unique : us.Nodup) :
    (∃ x, read us k x = some t) ↔ t.ClosedN k ∧ t.LevelWF us.length := by
  refine ⟨fun ⟨_,h⟩ => in_scope h, ?_⟩
  rintro ⟨terms,levels⟩
  induction t generalizing k with
  | bvar i => exact ⟨.bvar i,by simp [read,show i < k from terms]⟩
  | lit v => exact ⟨.lit v,rfl⟩
  | sort l =>
    obtain ⟨v,h⟩ := level_source unique levels
    exact ⟨.sort v,by simp [read,h]⟩
  | const n ls =>
    obtain ⟨xs,h⟩ := levels_source unique levels
    exact ⟨.const n xs,by simp [read,h]⟩
  | proj n i a ih =>
    obtain ⟨x,h⟩ := ih terms levels
    exact ⟨.proj n i x,by simp [read,h]⟩
  | app _ _ f a =>
    obtain ⟨x,h⟩ := f terms.1 levels.1
    obtain ⟨y,g⟩ := a terms.2 levels.2
    exact ⟨.app x y,by simp [read,h,g]⟩
  | lam _ _ dom body =>
    obtain ⟨x,h⟩ := dom terms.1 levels.1
    obtain ⟨y,g⟩ := body terms.2 levels.2
    exact ⟨.lam .anonymous x y .default,by simp [read,h,g]⟩
  | forallE _ _ dom body =>
    obtain ⟨x,h⟩ := dom terms.1 levels.1
    obtain ⟨y,g⟩ := body terms.2 levels.2
    exact ⟨.forallE .anonymous x y .default,by simp [read,h,g]⟩
  | letE _ _ _ dom value body =>
    obtain ⟨x,h⟩ := dom terms.1 levels.1
    obtain ⟨y,g⟩ := value terms.2.1 levels.2.1
    obtain ⟨z,f⟩ := body terms.2.2 levels.2.2
    exact ⟨.letE .anonymous x y z false,by simp [read,h,g,f]⟩

end Mettapedia.Languages.Lean.Spec.Source
