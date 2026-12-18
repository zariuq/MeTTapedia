module

public import Mettapedia.GSLT.Control.AddressedFrames
public import Mettapedia.GSLT.Control.ApproximatingSearch
public import Mettapedia.OSLF.MeTTaIL.PatternEnumeration
public import Mathlib.Data.String.Lemmas

/-!
# Enumerating single contractions in their contexts

A port opens a binder at fresh names. A list of names chosen once can
miss a successor containing one of those names free. The finite searches
therefore retain the earlier choices and offer new ones, while checking
that the result closes and reopens at exactly the same arguments.

Each result records its address. All positions, including repeated
collection members, can also be inspected individually.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.FrameEnumeration

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Substitution (freeVars)
open CollectionLaws (splice)
open LanguageDef.NamedFreeContext (openNames closeNames closeNames_openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Selector Address Take partOf restOf Cut Segment)
open FairOccurrenceEnumeration (Enumerates)

/-- Frames without ports impose no condition on names. Otherwise
finite support suffices. -/
def Supported (F : FrameSet) (root : Pattern → Pattern → Prop) (literals : List String) : Prop :=
  (∀ c args i, F.port () c args i = none) ∨ (F.Equivariant ∧ SupportedBy literals root)

def opening (n start : Nat) : List String :=
  (List.range n).map fun i => String.replicate (start + i) '_'

theorem opening_length (n start : Nat) : (opening n start).length = n := by
  simp [opening]

theorem opening_distinct (n start : Nat) : (opening n start).Nodup := by
  refine List.nodup_range.map ?_
  intro a b same
  have eq := congrArg String.length same
  simp only [String.length_replicate] at eq
  omega

theorem opening_fresh (n : Nat) (avoid : List String) :
    ∃ start, ∀ x ∈ opening n start, x ∉ avoid := by
  refine ⟨avoid.toFinset.sup String.length + 1,?_⟩
  intro x hx bad
  have short := Finset.le_sup (f := String.length) (s := avoid.toFinset) (List.mem_toFinset.mpr bad)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  rw [String.length_replicate] at short
  omega

/-- An abstracted result must be reversible, even on an open term.
The guard mentions the body and its image, never its display label. -/
def close (literals names : List String) (body result : Pattern) : Option Pattern :=
  let out := closeNames 0 names result
  if (∀ x ∈ names, x ∉ literals ∧ x ∉ freeVars body ∧ x ∉ freeVars out) ∧
      openNames 0 names out = result then some out else none

theorem close_iff (literals names : List String) (body result out : Pattern)
    (distinct : names.Nodup) :
    close literals names body result = some out ↔
      (∀ x ∈ names, x ∉ literals ∧ x ∉ freeVars body ∧ x ∉ freeVars out) ∧
      openNames 0 names out = result := by
  constructor
  · intro h
    simp only [close] at h
    split at h
    · rename_i ok; obtain rfl := Option.some.inj h; exact ok
    · contradiction
  · rintro ⟨fresh,rfl⟩
    unfold close
    rw [closeNames_openNames 0 names out distinct (fun x hx => (fresh x hx).2.2)]
    exact ite_eq_left ⟨fresh,rfl⟩

/-- The selected opening proves the universally fresh premise.
The new opening avoids the old tuple so the two are disjoint. -/
theorem enter {F : FrameSet} {root : Pattern → Pattern → Prop} {literals : List String}
    (h : Supported F root literals) {names : List String} {c : String}
    {args : List Pattern} {i : Nat} {b body result out : Pattern} {p : Address}
    {opened : List String → Unit}
    (position : F.port () c args i = some opened)
    (atArg : args[i]? = some b) (binder : binderOf b = some (names.length,body))
    (distinct : names.Nodup) (seen : FramedAt F root (openNames 0 names body) p result)
    (closed : close literals names body result = some out) :
    FramedAt F root (.apply c args) (.port i :: p) (.apply c (args.set i (withBody b out))) := by
  rcases h with no | ⟨frames,generic⟩
  · rw [no] at position; contradiction
  obtain ⟨away,rfl⟩ := (close_iff _ _ _ _ _ distinct).mp closed
  refine FramedAt.port (body' := out) (names ++ (literals ++ (freeVars body ++ freeVars out)))
    position atArg binder ?_
  intro ys len nodup fresh
  have new (x : String) (hx : x ∈ ys) : x ∉ names ∧ x ∉ literals ∧ x ∉ freeVars body ∧ x ∉ freeVars out := by
    simpa only [List.mem_append,not_or] using fresh x hx
  refine framedAt_rename_away frames generic (body := body) (body' := out) [] names ys
    len.symm distinct nodup (fun x hx hy => (new x hy).1 hx) (by simp) ?_ ?_ seen
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun old => (away _ old).2) (fun n => (new _ n).2.2)
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun old => (away _ old).1) (fun n => (new _ n).2.1)

/-- The finite list of binders to try grows independently of the
search for a child contraction at each opening. -/
def opens (literals : List String) (n d : Nat) (body : Pattern)
    (children : Pattern → List Pattern) : List Pattern :=
  (List.range (d+1)).flatMap fun start =>
    let names := opening n start
    (children (openNames 0 names body)).filterMap (close literals names body)

theorem opens_sound {F : FrameSet} {root : Pattern → Pattern → Prop} {literals : List String}
    (h : Supported F root literals) {c : String}
    {args : List Pattern} {i n d : Nat} {b body out : Pattern} {p : Address}
    {opened : List String → Unit} {children : Pattern → List Pattern}
    (position : F.port () c args i = some opened)
    (atArg : args[i]? = some b) (binder : binderOf b = some (n,body))
    (sound : ∀ s t, t ∈ children s → FramedAt F root s p t)
    (seen : out ∈ opens literals n d body children) :
    FramedAt F root (.apply c args) (.port i :: p) (.apply c (args.set i (withBody b out))) := by
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp seen
  obtain ⟨result,sub,closed⟩ := List.mem_filterMap.mp mem
  exact enter h position atArg (by rw [opening_length]; exact binder) (opening_distinct n j)
    (sound _ _ sub) closed

theorem opens_complete {literals : List String} {n : Nat} {body out : Pattern}
    {children : Nat → Pattern → List Pattern}
    (avoid : List String)
    (complete : ∀ xs : List String, xs.length = n → xs.Nodup → (∀ x ∈ xs, x ∉ avoid) →
      ∃ k, ∀ d ≥ k, openNames 0 xs out ∈ children d (openNames 0 xs body)) :
    ∃ k, ∀ d ≥ k, out ∈ opens literals n d body (children d) := by
  obtain ⟨start,fresh⟩ := opening_fresh n (avoid ++ (literals ++ (freeVars body ++ freeVars out)))
  have good (x) (hx : x ∈ opening n start) :
      x ∉ avoid ∧ x ∉ literals ∧ x ∉ freeVars body ∧ x ∉ freeVars out := by
    simpa only [List.mem_append,not_or] using fresh x hx
  obtain ⟨k,all⟩ := complete _ (opening_length n start) (opening_distinct n start) (fun x h => (good x h).1)
  refine ⟨max k start, fun d le => List.mem_flatMap.mpr ⟨start,List.mem_range.mpr (by omega),?_⟩⟩
  exact List.mem_filterMap.mpr ⟨_,all d (by omega),
    (close_iff _ _ _ _ _ (opening_distinct _ _)).mpr ⟨fun x h => (good _ h).2,rfl⟩⟩

scoped instance (set : Bool) (codes : List Take) (n : Nat) : Decidable (Cut set codes n) :=
  decidable_of_iff (codes.length = n ∧ (∀ k ∈ codes, k = .retain → set = true) ∧
    (∃ k ∈ codes, k ≠ .consume) ∧ ¬(codes.count .consume = 1 ∧ codes.count .retain = 0))
    ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

scoped instance (a b n : Nat) : Decidable (Segment a b n) :=
  decidable_of_iff (a + b ≤ n ∧ b ≠ 1 ∧ b < n)
    ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

variable (F : FrameSet) (literals : List String) (next : Nat → Pattern → List Pattern)

/-- A selector determines its subterm or its collection of occurrences.
The terminal cases apply the root contraction to just the selected part. -/
def run (n : Nat) : Address → Pattern → List Pattern
  | [], s => next n s
  | .argument i :: p, .apply c args =>
    match F.argument () c args i, args[i]? with
    | some _, some x => (run n p x).map fun y => .apply c (args.set i y)
    | _,_ => []
  | .port i :: p, .apply c args =>
    match F.port () c args i, args[i]? with
    | some _, some b =>
      match binderOf b with
      | some (arity,body) =>
        (opens literals arity n body (run n p)).map fun y => .apply c (args.set i (withBody b y))
      | none => []
    | _,_ => []
  | .consume i :: p, .collection ct elems rest =>
    match F.element () ct elems rest i, elems[i]? with
    | some _, some x => (run n p x).map fun y => .collection ct (elems.set i y) rest
    | _,_ => []
  | .keep i :: p, .collection .hashSet elems rest =>
    match F.element () .hashSet elems rest i, elems[i]? with
    | some _, some x => (run n p x).map fun y => .collection .hashSet (y :: elems) rest
    | _,_ => []
  | .group codes :: p, .collection ct elems rest =>
    match F.group () ct elems rest with
    | none => []
    | some (unit,_) =>
      if p = [] ∧ ct ≠ .vec ∧ Cut (ct == .hashSet) codes elems.length then
        (next n (packPart ct unit (partOf codes elems))).map fun y =>
          .collection ct (splice ⟨ct,unit⟩ y ++ restOf codes elems) rest
      else []
  | .segment a k :: p, .collection .vec elems rest =>
    match F.group () .vec elems rest with
    | none => []
    | some (unit,_) =>
      if p = [] ∧ Segment a k elems.length then
        (next n (packPart .vec unit ((elems.drop a).take k))).map fun y =>
          .collection .vec (elems.take a ++ splice ⟨.vec,unit⟩ y ++ elems.drop (a+k)) rest
      else []
  | _,_ => []
termination_by structural p _ => p

variable {F literals next} {root : Pattern → Pattern → Prop}
  (h : ∀ s, Enumerates (fun n => next n s) (root s))

include h in
theorem sound (names : Supported F root literals) (n : Nat) (p : Address) (s t : Pattern)
    (member : t ∈ run F literals next n p s) : FramedAt F root s p t := by
  induction p generalizing s t with
  | nil => exact .root ((h s).sound n t member)
  | cons sel p ih =>
    cases sel <;> cases s <;> try (simp only [run] at member; try contradiction)
    all_goals try
      rename_i ct vs tail
      cases ct <;> simp only [run] at member <;> try contradiction
    · split at member
      · rename_i u x f pos
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp member
        exact .argument f pos (ih x y hy)
      · contradiction
    · split at member
      · rename_i op b f pos
        split at member
        · rename_i k body hb
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp member
          exact opens_sound names f pos hb ih hy
        · contradiction
      · contradiction
    · split at member
      · rename_i u x f pos
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp member
        exact .consume f pos (ih x y hy)
      · contradiction
    · split at member
      · rename_i u x f pos
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp member
        exact .keep f pos (ih x y hy)
      · contradiction
    · split at member
      · contradiction
      · rename_i unit u f
        split at member
        · rename_i ok
          obtain ⟨rfl,ne,cut⟩ := ok
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp member
          exact .group f ne cut ((h _).sound n y hy)
        · contradiction
    · split at member
      · contradiction
      · rename_i unit u f
        split at member
        · rename_i ok
          obtain ⟨rfl,segment⟩ := ok
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp member
          exact .segment f segment ((h _).sound n y hy)
        · contradiction

include h in
theorem complete {s t : Pattern} {p : Address} (step : FramedAt F root s p t) (literals : List String) :
    ∃ k, ∀ n ≥ k, t ∈ run F literals next n p s := by
  induction step with
  | root contracts => exact (h _).complete _ contracts
  | argument f pos _ ih =>
    obtain ⟨k,after⟩ := ih
    refine ⟨k,fun n le => ?_⟩
    rw [run,f,pos]
    exact List.mem_map.mpr ⟨_,after n le,rfl⟩
  | @port c args i b m body out p op avoid f pos binder _ ih =>
    obtain ⟨k,after⟩ := opens_complete (literals := literals)
      (children := fun n => run F literals next n p) (body := body) (out := out) avoid ih
    refine ⟨k,fun n le => ?_⟩
    simp only [run,f,pos,binder]
    exact List.mem_map.mpr ⟨_,after n le,rfl⟩
  | consume f pos _ ih =>
    obtain ⟨k,after⟩ := ih
    refine ⟨k,fun n le => ?_⟩
    rw [run,f,pos]
    exact List.mem_map.mpr ⟨_,after n le,rfl⟩
  | keep f pos _ ih =>
    obtain ⟨k,after⟩ := ih
    refine ⟨k,fun n le => ?_⟩
    rw [run,f,pos]
    exact List.mem_map.mpr ⟨_,after n le,rfl⟩
  | group f ne cut one =>
    obtain ⟨k,after⟩ := (h _).complete _ one
    refine ⟨k,fun n le => ?_⟩
    simp only [run,f,true_and]
    rw [ite_eq_left ⟨ne,cut⟩]
    exact List.mem_map.mpr ⟨_,after n le,rfl⟩
  | segment f segment one =>
    obtain ⟨k,after⟩ := (h _).complete _ one
    refine ⟨k,fun n le => ?_⟩
    simp only [run,f,segment,true_and,ite_true]
    exact List.mem_map.mpr ⟨_,after n le,rfl⟩

include h in
theorem at_address (names : Supported F root literals) (s : Pattern) (p : Address) :
    Enumerates (fun n => run F literals next n p s) (FramedAt F root s p) :=
  ⟨fun n t ok => sound h names n p s t ok,fun _ step => complete h step literals⟩

#print axioms at_address

/-! ## All addresses -/

scoped instance : Encodable Take :=
  Encodable.ofLeftInverse (fun v => match v with
    | .stay => 0 | .consume => 1 | .retain => 2)
    (fun n : Nat => match n with
    | 0 => .stay | 1 => .consume | _ => .retain) (by intro a; cases a <;> rfl)

/-- The four one-place selectors, the disposition of a finite carrier
and a pair of endpoints of a segment all have finite descriptions. -/
def key : Selector → Nat × Nat × Nat × List Take
  | .argument i => (0,i,0,[])
  | .port i => (1,i,0,[])
  | .consume i => (2,i,0,[])
  | .keep i => (3,i,0,[])
  | .group code => (4,0,0,code)
  | .segment i n => (5,i,n,[])

def fromKey : Nat × Nat × Nat × List Take → Selector
  | (0,i,_,_) => .argument i
  | (1,i,_,_) => .port i
  | (2,i,_,_) => .consume i
  | (3,i,_,_) => .keep i
  | (4,_,_,code) => .group code
  | (_,i,n,_) => .segment i n

scoped instance : Encodable Selector :=
  Encodable.ofLeftInverse key fromKey (by intro a; cases a <;> rfl)

open PatternEnumeration (initial covered)

/-- Known addresses accelerate discovery. A later rank still examines
every unlisted address. -/
def positions (F : FrameSet) (literals : List String) (next : Nat → Pattern → List Pattern)
    (hints : List Address) (n : Nat) (s : Pattern) : List (Address × Pattern) :=
  (hints ++ initial Address n).flatMap fun p =>
    (run F literals next n p s).map (fun t => (p,t))

include h in
theorem positions_exact (names : Supported F root literals) (hints : List Address) (s : Pattern) :
    Enumerates (fun n => positions F literals next hints n s)
      (fun r => FramedAt F root s r.1 r.2) := by
  constructor
  · intro n r hit
    obtain ⟨p,_,hr⟩ := List.mem_flatMap.mp hit
    obtain ⟨t,member,rfl⟩ := List.mem_map.mp hr
    exact sound h names n p s t member
  · rintro ⟨p,t⟩ step
    obtain ⟨k,after⟩ := complete h step literals
    refine ⟨max k (Encodable.encode p),fun n le => List.mem_flatMap.mpr ?_⟩
    exact ⟨p,List.mem_append_right hints (covered p (by omega)),
      List.mem_map.mpr ⟨t,after n (by omega),rfl⟩⟩

def outputs (F : FrameSet) (literals : List String) (next : Nat → Pattern → List Pattern)
    (hints : List Address) (n : Nat) (s : Pattern) : List Pattern :=
  (positions F literals next hints n s).map Prod.snd

include h in
theorem outputs_exact (names : Supported F root literals) (hints : List Address) (s : Pattern) :
    Enumerates (fun n => outputs F literals next hints n s)
      (fun t => ∃ p, FramedAt F root s p t) := by
  have ps := positions_exact h names hints s
  constructor
  · intro n t member
    obtain ⟨⟨p,t⟩,atPos,rfl⟩ := List.mem_map.mp member
    exact ⟨p,ps.sound n _ atPos⟩
  · rintro t ⟨p,step⟩
    obtain ⟨k,after⟩ := ps.complete (p,t) step
    exact ⟨k,fun n le => List.mem_map.mpr ⟨(p,t),after n le,rfl⟩⟩

#print axioms positions_exact
#print axioms outputs_exact

end Mettapedia.GSLT.Control.FrameEnumeration
