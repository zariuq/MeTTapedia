module

public import Mettapedia.Languages.MeTTa.PeTTa.MatchValueExtension

/-! # Which coordinates of a PeTTa value can a stored head discriminate?
Index coordinates may come from another clause. Each occurrence must
justify the *entire* path before storing a key at that coordinate.
Ordinary expression ports are not the authored operands of binary cons.
Logical first/rest probes are a separate optional observation. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ValuePatternProbes
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open SpaceSemantics

inductive Axis | port (n : Nat) | first | rest deriving Repr, DecidableEq
inductive Form | other | fields (xs : List Atom) | listPattern (h t : Atom)
def form : Atom → Form
  | .expression [.symbol "cons",a,b] => .listPattern a b
  | .expression ps => .fields ps
  | _ => .other
theorem form_ordinary (ps : List Atom) (ok : ∀ a b, ps≠[.symbol "cons",a,b]) :
    form (.expression ps)=.fields ps := by rw [form]; exact ok

def child (p : Atom) (component : Axis) : Option Atom :=
  match form p,component with
  | .fields ps,.port i => ps[i]?
  | .listPattern h _,.first => some h
  | .listPattern _ t,.rest => some t
  | _,_ => none
def descend (v : Atom) (component : Axis) : Option Atom :=
  match v,component with
  | .expression vs,.port i => vs[i]?
  | .expression (h::_),.first => some h
  | .expression (_::t),.rest => some (.expression t)
  | _,_ => none

theorem element {b e : Subst} {ps vs : List Atom} (m : ValueMatches b ps vs e) (i : Nat) {p}
    (at_ : ps[i]?=some p) : ∃ v mid out, vs[i]?=some v ∧ ValueMatch mid p v out := by
  induction i generalizing b e ps vs with
  | zero => cases m with
    | nil => cases at_
    | cons left _ => cases at_; exact ⟨_,_,_,rfl,left⟩
  | succ i ih => cases m with
    | nil => cases at_
    | cons _ right => exact ih right at_

theorem path_component {b e : Subst} {p v : Atom} (m : ValueMatch b p v e) (a : Axis) {q}
    (at_ : child p a=some q) : ∃ w mid out, descend v a=some w ∧ ValueMatch mid q w out := by
  cases m with
  | cons left right =>
    cases a with
    | port _ => cases at_
    | first => cases at_; exact ⟨_,_,_,rfl,left⟩
    | rest => cases at_; exact ⟨_,_,_,rfl,right⟩
  | expression plain fields =>
    simp only [child,form_ordinary _ plain] at at_
    cases a with
    | port i => exact element fields i at_
    | first | rest => cases at_
  | atomic non m =>
    cases m <;> first | cases a <;> cases at_ | exact (non _ rfl).elim

inductive Key | symbol (s : String) | arity (n : Nat) deriving Repr, DecidableEq
def key (p : Atom) : Option Key :=
  match form p with
  | .fields ps => some (.arity ps.length)
  | _ => match p with | .symbol s => some (.symbol s) | _ => none
def observedKey : Atom → Option Key
  | .expression xs => some (.arity xs.length)
  | .symbol s => some (.symbol s)
  | _ => none

private theorem lengths {b e : Subst} {ps vs} (m : ValueMatches b ps vs e) : ps.length=vs.length := by
  induction ps generalizing b e vs with
  | nil => cases m; rfl
  | cons _ _ ih => cases m with | cons _ tail => exact congrArg Nat.succ (ih tail)

theorem key_sound {b e : Subst} {p v : Atom} (m : ValueMatch b p v e) {k} (known : key p=some k) :
    observedKey v=some k := by
  cases m with
  | cons _ _ => cases known
  | expression plain fields =>
    simp only [key,form_ordinary _ plain] at known; simpa only [observedKey,← lengths fields] using known
  | atomic non m =>
    cases m <;> first | exact known | cases known | exact (non _ rfl).elim

abbrev Path := List Axis
/-- A classifier supplied by the occurrence owner can make a boundary
more opaque. A deeper key can never reopen an opaque prefix. -/
def compile (allow : Path → Atom → Bool) (at_ : Path) (p : Atom) : Path → Option Key
  | [] => if allow at_ p then key p else none
  | a::more => if allow at_ p then (child p a).bind (fun q => compile allow (a::at_) q more) else none

def focus (v : Atom) : Path → Option Atom
  | [] => some v
  | a::more => (descend v a).bind (fun x => focus x more)

theorem licensed (allow : Path → Atom → Bool) (at_ : Path) {p v : Atom} {b e : Subst}
    (m : ValueMatch b p v e) (path : Path) {k} (ok : compile allow at_ p path=some k) :
    ∃ w, focus v path=some w ∧ observedKey w=some k := by
  induction path generalizing p v b e at_ with
  | nil =>
    simp only [compile] at ok; split at ok
    · exact ⟨_,rfl,key_sound m ok⟩
    · cases ok
  | cons a rest ih =>
    simp only [compile] at ok; split at ok
    · obtain ⟨q,hq,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨w,mid,out,hv,sub⟩ := path_component m a hq
      obtain ⟨z,part,tag⟩ := ih (a::at_) sub more
      exact ⟨z,by simp [focus,hv,part],tag⟩
    · cases ok

inductive Answer | pending | absent | known (k : Key) deriving Repr, DecidableEq
def observe (v : Atom) (p : Path) : Answer := match focus v p with
  | none => .absent
  | some t => ((observedKey t).map Answer.known).getD .pending
def keep : Option Key → Answer → Bool
  | none,_ | _,.pending => true
  | some _,.absent => false
  | some a,.known b => a == b

theorem no_false_negative (allow : Path → Atom → Bool) {p v : Atom} {b e : Subst}
    (m : ValueMatch b p v e) (path : Path) (reply : Answer) (genuine : reply=.pending ∨ reply=observe v path) :
    keep (compile allow [] p path) reply=true := by
  cases h : compile allow [] p path with
  | none => rfl
  | some k =>
    obtain ⟨t,at_,tag⟩ := licensed allow [] m path h
    rcases genuine with rfl|rfl <;> simp [keep,observe,at_,tag]

end Mettapedia.Languages.MeTTa.PeTTa.ValuePatternProbes

