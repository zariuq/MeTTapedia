module

public import Mettapedia.Languages.Lean.Spec.Versions.StringDirect

/-!
# Stability under extensions of the declaration library

An interpretation supported entirely by the byte layout and a validity
proof remains supported when new declarations are added. In particular
the introduction of a character encoder of any behavior cannot change
the result of a previously available field read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open _root_.Lean (Name)
open Lean4Lean

variable {E F : Env} {t u : Theory} {n : Name} {T : Expr}

namespace Bytes

variable {k : Constructors}

private theorem kept {ls : List VLevel} (more : E.LE F)
    (ok : Check.constJ E 0 .safe n ls ls = some T) :
    Check.constJ F 0 .safe n ls ls = some T := by
  unfold Check.constJ at ok ⊢
  cases h : E.lookup n with
  | none => rw [h] at ok; contradiction
  | some c => rw [h] at ok; rw [more.lookup h]; exact ok

private theorem at_byte_later (more : E.LE F) (ok : atByte E n = some T) : atByte F n = some T := by
  unfold atByte at ok ⊢
  split at ok
  · rename_i _ _ found
    rw [kept more found]
    exact ok
  · contradiction

private theorem resolved_later (more : E.LE F) (ok : resolve E = some k) :
    resolve F = some k := by
  unfold resolve at ok ⊢
  split at ok
  · rename_i _ _ _ a b
    rw [more.lookup a,more.lookup b]
    exact ok
  · contradiction

theorem Ready.grows (ok : Ready E k) (more : E.LE F) : Ready F k :=
  ⟨resolved_later more ok.constructors,more.lookup ok.nat,kept more ok.zero,kept more ok.succ,
    kept more ok.byteType,kept more ok.fromNat,at_byte_later more ok.nil,at_byte_later more ok.cons,
    at_byte_later more ok.arrayMk,kept more ok.result,kept more ok.pack⟩

theorem mono_grows (more : E.LE F) (ok : mono E n = some T) : mono F n = some T :=
  kept more ok

end Bytes

namespace Text

open Bytes

theorem Shape.Installed.grows {d : Shape} (ok : Shape.Installed t d) (more : Grows t u) :
    Shape.Installed u d := by
  refine ⟨more.revision.symm.trans ok.revision,more.visible.lookup ok.family,
    more.visible.lookup ok.constructor,mono_grows more.visible ok.byteType,?_⟩
  intro g inside
  have yes := ok.declared g inside
  cases g <;> exact decide_eq_true (mono_grows more.visible (of_decide_eq_true yes))

theorem Available.grows {k : Constructors} (ok : Available t k) (more : Grows t u) :
    Available u k := by
  obtain ⟨ready,d,installed,proof⟩ := ok
  refine ⟨ready.grows more.visible,d,installed.grows more,?_⟩
  intro g inside
  obtain ⟨p,c,step,nn,all,cs,recFlag,reflex,index,header,hit,ctor⟩ := proof g inside
  refine ⟨p,c,?_,nn,all,cs,recFlag,reflex,index,more.visible.lookup header,hit,
    more.visible.lookup ctor⟩
  cases g with
  | fixed => exact step
  | applied => exact more.visible.lookup step

theorem read_after_extension {k : Constructors} {i : Nat} {x : Expr} {xs : List UInt8}
    (more : Grows t u) (yes : readField t k n i x = some xs) :
    readField u k n i x = some xs := by
  obtain ⟨s,rfl,rfl,rfl,allowed,ok,rfl⟩ := readField_iff.mp yes
  exact readField_iff.mpr ⟨s,rfl,rfl,rfl,more.keep allowed,ok.grows more,rfl⟩

end Text
end Mettapedia.Languages.Lean.Spec.Revision
