module

import all Init.Prelude
public import Mettapedia.Languages.MeTTa.Relay.InterfaceRelocation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ScopedPrefix

/-!
# Moving a partially applied computation to an admitted module

A named slot in the saved prefix can move to another position.
An exposed equation must be supplied at that position. Other slots
contribute parameters; their values need not have been preserved.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.PrefixRelocation

open SignatureFormation TransparentComparison DependentInterface InterfaceRelocation
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open ScopedPrefix
open WrittenPrefix (spine)

variable {s t v : Frame} {p : Reading s} {r : Reading t} {out : Reading v}
    {Q : Rules Tower.Head} {entries : List Entry} {ds : List Binding}
    {d : Table Tower.Head s.size} {reads : List (Fin s.size)}

/-- Only activated slots require a body in the selected interface. -/
def Disclosed (s : Frame) (entries : List Entry) (d : Table Tower.Head s.size)
    (reads : List (Fin s.size)) :=
  ∀ i ∈ reads, ∀ rhs, d i = some rhs →
    ∃ e ∈ entries, ∃ value, e.body = some value ∧
      resolve s.names e.name = some (.var i) ∧ readSource s value = some rhs

theorem Disclosed.realize (visible : Disclosed s entries d reads) (change : Link Q p r)
    (offers : ∀ e ∈ entries, Supplies Q r e) :
    Realizes d (fun i => r.assign (change.pos i)) reads := by
  intro i hi rhs equation
  obtain ⟨e,he,x,body,name,source⟩ := visible i hi _ equation
  obtain ⟨j,A,origin,_,_,_,implement⟩ := offers e he
  have named := change.names e.name _ name
  change resolve t.names e.name = some (.var (change.pos i)) at named
  obtain rfl := Tm.var.inj (Option.some.inj (origin.symm.trans named))
  obtain ⟨z,read,eq⟩ := implement x body
  obtain rfl := Option.some.inj (read.symm.trans (change.reads source))
  rw [ATm.erase_rename, subst_rename] at eq
  exact eq.symm

open NumbersWithIdentity

variable {l : Levels} {f u A : ATm Tower.Head s.size}
    {xs ys : List (ATm Tower.Head s.size)}

/-- Read the old names at the new positions, not at their old numeric
offsets. The residual and the result type are both interpreted again. -/
theorem relocated (link : Link (rules l) p r)
    (visible : Disclosed s entries d reads) (offers : ∀ e ∈ entries, Supplies (rules l) r e)
    (formed : CtxFormed (rules l) r.target)
    (call : At (rules l) p (spine f (xs ++ ys)) A)
    (path : Run d f xs reads u) :
    let read := fun x => subst r.assign (rename link.pos x)
    Typed (rules l) r.target (read (spine u ys).erase) (read A.erase) ∧
    Equal (rules l) r.target (read (spine f (xs ++ ys)).erase)
      (read (spine u ys).erase) (read A.erase) := by
  intro read
  have source := call.erase.substitute link.typed
  simp only [ATm.erase_through,link.term,subst_rename] at source
  have env := visible.realize link offers
  have checked := path.typed (S := setting l) (facts l) (roots l) (heads l)
    (ys := ys) formed env source
  simp only [read,subst_rename]
  exact checked

theorem transfer (use : DeclName → Bool) {budget fuel : Nat}
    (initial : CtxFormed (rules l) out.target)
    (seen : scan ⟨v,out⟩ entries = some ⟨s,p⟩)
    (source : accepts l fuel p (spine f (xs ++ ys)) A = true)
    (installed : install l budget ⟨v,out⟩ ds = some ⟨t,r⟩)
    (kept : entries ⊆ ds.map (present use))
    (visible : Disclosed s entries d reads) (path : Run d f xs reads u) :
    ∃ link : Link (rules l) p r,
      let read := fun x => subst r.assign (rename link.pos x)
      Typed (rules l) r.target (read (spine u ys).erase) (read A.erase) ∧
      Equal (rules l) r.target (read (spine f (xs ++ ys)).erase)
        (read (spine u ys).erase) (read A.erase) := by
  have admitted := install_sound installed
  obtain ⟨link⟩ := InterfaceRelocation.move use seen admitted kept
  obtain ⟨_,offers⟩ := supplied use admitted
  exact ⟨link,relocated link visible (fun e he => offers e (kept he)) (admitted.formed initial)
    (accepts_sound source).2 path⟩

namespace Controls

open DependentInterface.Controls (base levels report z num)

def pick : Binding :=
  ⟨`pick, .pi num (.pi (.const `Nat) (.const `Nat)), .lamBare (.lamBare (.var 1)), false⟩

def showBody (k : DeclName) := decide (k = `pick)

def old := [pick,report z]
def changed := [report (.app (.const `succ) z),pick]

def signature := old.map (present showBody)
def nat {n} : Tm Tower.Head n := .const TowerNumbersModel.num
def baseFn := Frame.empty.add `pick (.pi nat (.pi nat nat))
def source := baseFn.add `report nat
def image : Reading source :=
  ((Reading.initial Frame.empty).add pick (.pi nat (.pi nat nat)) (.lam (.lam (.var 1)))).add
    {report z with opaqueBody := true} nat (.const TowerNumbersModel.zero)

def rows : Table Tower.Head 2 :=
  Fin.cases none fun _ => some (.lamBare (.lamBare (.var 1)))

theorem setup : scan base signature = some ⟨source,image⟩ := by rfl

theorem applies :
    Run rows (.var 1) [.var 0] [1] (.lamBare (.var 1)) :=
  .use (.slot (by rfl) (.bare _)) (.stop _)

theorem exposed : Disclosed source signature rows [(1 : Fin 2)] := by
  intro i hi rhs lookup
  obtain rfl := List.mem_singleton.mp hi
  change some (.lamBare (.lamBare (.var 1))) = some rhs at lookup
  obtain rfl := Option.some.inj lookup
  exact ⟨present showBody pick, List.mem_cons_self ..,pick.value,rfl,rfl,rfl⟩

theorem admits : (install levels 96 base changed).isSome = true := by decide +kernel

theorem applied : accepts levels 96 image
    (spine (.var (1 : Fin 2)) [.var (0 : Fin 2),.const TowerNumbersModel.zero]) (.const TowerNumbersModel.num) = true := by
  decide +kernel

def target := (Frame.empty.add `report nat).add `pick (.pi nat (.pi nat nat))

def dest : Reading target :=
  ((Reading.initial Frame.empty).add (report (.app (.const `succ) z)) nat
    (.app (.const TowerNumbersModel.succ) (.const TowerNumbersModel.zero))).add
      pick (.pi nat (.pi nat nat)) (.lam (.lam (.var 1)))

theorem installed : install levels 96 base changed = some ⟨target,dest⟩ := by
  let a : ATm Tower.Head 0 := .const TowerNumbersModel.num
  let z' : ATm Tower.Head 0 := .app (.const TowerNumbersModel.succ) (.const TowerNumbersModel.zero)
  let after := (Reading.initial Frame.empty).add (report (.app (.const `succ) z)) nat z'.erase
  let b : ATm Tower.Head 1 := .const TowerNumbersModel.num
  have two (x y : Bool) (state : State) :
      (if x then (if y then some state else none) else none).isSome = true →
      (if x then (if y then some state else none) else none) = some state := by
    cases x <;> cases y <;> simp
  exact two (accepts levels 96 (Reading.initial Frame.empty) z' a)
    (accepts levels 96 after (.lamBare (.lamBare (.var 1))) (.pi b (.pi (.const TowerNumbersModel.num)
      (.const TowerNumbersModel.num)))) ⟨target,dest⟩ admits

theorem wrong_position :
    resolve source.names `pick = some (.var (1 : Fin 2)) ∧
    resolve target.names `pick = some (.var (0 : Fin 2)) ∧
    resolve target.names `pick ≠ some (.var (1 : Fin 2)) := by decide +kernel

def one {n} : Tm Tower.Head n := .app (.const TowerNumbersModel.succ) (.const TowerNumbersModel.zero)

theorem after_edit :
    Equal (rules levels) .nil
      (.app (.app (.lam (.lam (.var 1))) one) (.const TowerNumbersModel.zero))
      (.app (.lam one) (.const TowerNumbersModel.zero)) nat := by
  have kept : signature ⊆ changed.map (present showBody) := by
    intro e he
    rcases List.mem_cons.mp he with rfl | prior
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    obtain rfl := List.mem_singleton.mp prior
    exact List.mem_cons_self ..
  obtain ⟨link,_,eq⟩ := PrefixRelocation.transfer showBody
    (xs := [.var (0 : Fin 2)]) (ys := [.const TowerNumbersModel.zero])
    (f := .var (1 : Fin 2)) .nil setup applied installed kept exposed applies
  have first := link.names `pick _ wrong_position.1
  have second := link.names `report (.var (0 : Fin 2)) (by rfl)
  change some (Tm.var (0 : Fin 2) : Tm Tower.Head 2) = some (.var (link.pos (1 : Fin 2))) at first
  change some (Tm.var (1 : Fin 2) : Tm Tower.Head 2) = some (.var (link.pos (0 : Fin 2))) at second
  have pos : link.pos = (fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0) := by
    funext i
    fin_cases i
    · exact (Tm.var.inj (Option.some.inj second)).symm
    · exact (Tm.var.inj (Option.some.inj first)).symm
  dsimp only at eq
  rw [pos] at eq
  exact eq

theorem changed_result :
    Equal (rules levels) .nil
      (.app (.app (.lam (.lam (.var 1))) one) (.const TowerNumbersModel.zero)) one nat := by
  have residual := after_edit
  have computed := Typed.beta_preserve (S := setting levels) (facts levels)
    CtxFormed.nil (Equal.typed (S := setting levels) residual .nil).2
  exact .trans residual computed.2

theorem hidden_method :
    ¬ ∃ trace w, Run (restrict rows (fun _ => false)) (.var 1) [.var 0] trace w := by
  rw [applies.restrict_iff]
  simp

end Controls

end Mettapedia.Languages.MeTTa.Relay.PrefixRelocation
