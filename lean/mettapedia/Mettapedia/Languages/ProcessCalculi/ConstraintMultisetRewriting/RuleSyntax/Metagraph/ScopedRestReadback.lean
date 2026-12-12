module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRestTransfer
public import Mettapedia.OSLF.Syntax.PatternAsBindingSignature
public import Mettapedia.GSLT.LanguageDef.WellSorted

/-! # Checked residual transfer on the existing Pattern representation
The declared capture spine, not a difference of two depths, identifies
the variables that may travel. An unresolved splice is not an object
value. Free object names remain names; this operation does not turn them
into live unification variables. Authored multi-sort admission is separate
from the one-sort Pattern presentation used for scope here. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRestReadback
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ScopedSyntax (fromPattern? toPattern_fromPattern?)
open Mettapedia.OSLF.Binding Mettapedia.OSLF.Binding.PatternPresentation
open Mettapedia.GSLT.LanguageDef.WellSorted (isObjectPattern)

abbrev ScopedTerm (n : Nat) := Term patSig (ctxOf n) PatSrt.pat

def read (n : Nat) (p : Pattern) : Option (ScopedTerm n) :=
  if isObjectPattern p then (fromPattern? n p).map toTerm else none

theorem read_sound {n : Nat} {p : Pattern} {t : ScopedTerm n} (ok : read n p = some t) :
    isObjectPattern p = true ∧ erase t = p := by
  unfold read at ok; split at ok
  · obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨‹_›,(erase_toTerm v).trans (toPattern_fromPattern? h)⟩
  · contradiction

def args (n : Nat) : (ps : List Pattern) → Option (PartTransfer.Spine patSig (ctxOf ps.length) (ctxOf n))
  | [] => some .nil
  | x::xs => do let t ← read n x; let ts ← args n xs; return .cons t ts

def transfer (fromDepth toDepth : Nat) (capture actual : List Pattern) (k : CollType) (value : Pattern) : Option Pattern := do
  let .collection kind values none := value | none
  if kind != k then none else
    if eq : capture.length = actual.length then
      let cs ← args fromDepth capture
      let us ← args toDepth actual
      let xs ← values.mapM (read fromDepth)
      let out ← ScopedRestTransfer.move? cs (eq.symm ▸ us) xs
      return .collection k (out.map erase) none
    else none

private theorem read_list {n : Nat} (xs : List Pattern) (ts : List (ScopedTerm n))
    (ok : xs.mapM (read n) = some ts) : ts.map erase = xs := by
  induction xs generalizing ts with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨v,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,ht,end_⟩ := Option.bind_eq_some_iff.mp rest
    cases end_; exact congrArg₂ List.cons (read_sound h).2 (ih _ ht)

theorem transfer_exact (n m : Nat) (capture actual members : List Pattern) (k : CollType) (target : Pattern) :
    transfer n m capture actual k (.collection k members none) = some target ↔
      ∃ (eq : capture.length = actual.length) (cs : PartTransfer.Spine patSig (ctxOf capture.length) (ctxOf n))
        (us : PartTransfer.Spine patSig (ctxOf actual.length) (ctxOf m)) (sel : VariableArguments cs)
        (bodies : List (ScopedTerm capture.length)),
        args n capture = some cs ∧ args m actual = some us ∧ recognizeVariableArguments cs = some sel ∧
        members.mapM (read n) = some (bodies.map (rename sel.rho)) ∧
        target = .collection k ((ScopedRestTransfer.use (eq.symm ▸ us) bodies).map erase) none := by
  by_cases eq : capture.length = actual.length
  · simp only [transfer,bne_self_eq_false,Bool.false_eq_true,ite_false,eq,↓reduceDIte]
    constructor
    · intro h
      obtain ⟨cs,hcs,r⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨us,hus,r⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨xs,hx,r⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨out,run,pub⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨sel,bs,valid,pre,rfl⟩ := (ScopedRestTransfer.move_exact (S := patSig) cs (eq.symm ▸ us) xs out).mp run
      exact ⟨True.intro,cs,us,sel,bs,hcs,hus,valid,pre ▸ hx,(Option.some.inj pub).symm⟩
    · rintro ⟨_,cs,us,sel,bs,hcs,hus,valid,hx,rfl⟩
      have run := (ScopedRestTransfer.move_exact cs (eq.symm ▸ us) (bs.map (rename sel.rho)) _).mpr ⟨sel,bs,valid,rfl,rfl⟩
      exact Option.bind_eq_some_iff.mpr ⟨cs,hcs,Option.bind_eq_some_iff.mpr ⟨us,hus,
        Option.bind_eq_some_iff.mpr ⟨_,hx,Option.bind_eq_some_iff.mpr ⟨_,run,rfl⟩⟩⟩⟩
  · simp [transfer,eq]

theorem keeps_shape {n m : Nat} {capture actual members : List Pattern} {k} {target : Pattern}
    (ok : transfer n m capture actual k (.collection k members none) = some target) :
    ∃ ys, target = .collection k ys none ∧ ys.length = members.length ∧
      ∀ p ∈ ys, p.isWellScopedAt m = true := by
  obtain ⟨eq,cs,us,sel,bs,_,_,_,input,rfl⟩ := (transfer_exact ..).mp ok
  let out := ScopedRestTransfer.use (eq.symm ▸ us) bs
  have count := congrArg List.length (read_list members _ input)
  refine ⟨_,rfl,?_,?_⟩
  · simpa [ScopedRestTransfer.use] using count
  · intro p h; obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    simpa [ctxOf] using erase_isWellScopedAt t

theorem unresolved_is_not_empty (n m : Nat) (cs us : List Pattern) (k : CollType) (xs : List Pattern) (name : String) :
    transfer n m cs us k (.collection k xs (some name)) = none := rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRestReadback
