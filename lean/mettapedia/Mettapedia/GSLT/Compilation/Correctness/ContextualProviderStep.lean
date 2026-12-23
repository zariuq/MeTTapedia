module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualPresentations

/-!
# A change of provider vocabulary

This is a two-stage application of the filtered theorem. The second
installation may have extra providers in any positions. Each old label
has to name its original service at the new address. Both installations
must accept the same selected grammar reading.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Offer

open _root_.CategoryTheory
open Control.ListedStageRoutes
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleExecution

def next : false ⟶ true := homOfLE (by decide)

def pair : PresentedRoutes.Presentation Bool where
  arrows
    | 0 => some ⟨false,true,next⟩
    | _ => none
  equations _ := none

theorem word {i j : Bool} {f : i ⟶ j} {w : List Nat}
    (seen : pair.read i w = some ⟨j,f⟩) : w = if i = j then [] else [0] := by
  cases w with
  | nil =>
    have same := congrArg (Option.map Sigma.fst) seen
    simp [PresentedRoutes.Presentation.read,readRoute] at same
    simp [same]
  | cons n rest =>
    cases n with
    | succ n => simp [pair,PresentedRoutes.Presentation.read,readRoute] at seen
    | zero =>
      cases i with
      | true => simp [pair,PresentedRoutes.Presentation.read,readRoute] at seen
      | false =>
        cases rest with
        | nil =>
          have same := congrArg (Option.map Sigma.fst) seen
          simp [pair,PresentedRoutes.Presentation.read,readRoute] at same
          simp [← same]
        | cons m ms =>
          cases m <;> simp [pair,PresentedRoutes.Presentation.read,readRoute] at seen

theorem free : pair.Free where
  generated := by
    intro i j f
    cases i <;> cases j
    · rw [Subsingleton.elim f (𝟙 false)]
      exact .id _
    · rw [Subsingleton.elim f next]
      exact .of next ⟨0,rfl⟩
    · exact False.elim ((by decide : ¬ true ≤ false) (leOfHom f))
    · rw [Subsingleton.elim f (𝟙 true)]
      exact .id _
  unique := by
    intro i j f x y l r
    rw [word l,word r]

def leg : (i : Bool) → i ⟶ true
  | false => next
  | true => 𝟙 _

def route : Bool → List Nat
  | false => [0]
  | true => []

theorem certified (S : Finset Bool) (E : List Nat) :
    pair.Certified S E true route (fun i _ => leg i) := by
  constructor
  · intro i _
    cases i
    · simp [pair,PresentedRoutes.Presentation.read,readRoute,leg,route]
    · rfl
  · intro n _ d found
    cases n with
    | succ n => contradiction
    | zero =>
      cases Option.some.inj found
      refine ⟨Encodable.encode ([] : List PresentedRoutes.Edit),?_⟩
      simp [PresentedRoutes.Presentation.tryRank,PresentedRoutes.Presentation.applyEdits,route]

theorem supported : pair.Supported := by
  intro S E _
  exact ⟨true,route,fun i hi => ⟨leg i,(certified S E).1 i hi⟩,(certified S E).2⟩

variable {s : Submission} (r : Offer s) (address : Nat → Nat)
    (stable : s.program.routes r.services address)


def sameService (s t : Service) : Bool := decide (s = t)

theorem sameService_iff (s t : Service) : sameService s t ↔ s = t :=
  decide_eq_true_iff

def addresses (address : Nat → Nat) : Bool :=
  (List.finRange s.program.services.length).all fun i =>
    r.services[address i.val]?.any (sameService (s.program.services.get i))

theorem addresses_iff : r.addresses address ↔ s.program.routes r.services address := by
  simp only [addresses,List.all_eq_true,List.mem_finRange,forall_const,Option.any_eq_true,
    sameService_iff,exists_eq_right']
  constructor
  · intro h i v seen
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp seen
    exact h ⟨i,hi⟩
  · intro h i
    exact h i.val _ (List.getElem?_eq_getElem i.isLt)

def input : Bool → Submission
  | false => s
  | true => r.submission

def pairAction : Actions pair where
  input := r.input
  act := by
    intro i j _
    cases i <;> cases j <;> exact id
  unit := by intro i; cases i <;> intro x <;> rfl
  join := by intro i j k _ _; cases i <;> cases j <;> cases k <;> intro x <;> rfl
  images := by
    rintro i j u ⟨n,h⟩
    cases n with
    | succ n => contradiction
    | zero =>
      cases Option.some.inj h
      exact r.images address stable
  agree := by
    rintro i j u v ⟨n,l,q,h,_⟩
    contradiction

def sites := [false,true]

def start (_ : Unit) : sites.toFinset := ⟨false,by simp [sites]⟩

theorem inside : pair.Inside sites.toFinset [0] := by
  intro i h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨⟨false,true,next⟩,rfl,by simp [sites],by simp [sites]⟩


open Mettapedia.Computability

private theorem capacity {C L : Type} [DecidableEq C] (rules : Rules C L)
    (seen : List C) (lines : List (C × L)) :
    (lines.foldl (acceptLine rules) seen).length ≤ seen.length + lines.length := by
  induction lines generalizing seen with
  | nil => simp
  | cons l rest ih =>
    rw [List.foldl_cons,List.length_cons]
    apply le_trans (ih _)
    unfold acceptLine
    split
    · split
      · simp
        omega
      · omega
    · omega

/-- If all submitted lines succeed, every used label is defined.
Extra rules in the receiver cannot retroactively validate a skipped line. -/
private theorem entries {C L M : Type} [DecidableEq C] (source : Rules C L)
    (target : Rules C M) (f : L → M)
    (maps : ∀ x l ps, source x l = some ps → target x (f l) = some ps)
    (seen : List C) (lines : List (C × L))
    (ok : lines.foldl (acceptLine source) seen = seen ++ lines.map Prod.fst) :
    (lines.map (Prod.map id f)).foldl (acceptLine target) seen = seen ++ lines.map Prod.fst := by
  induction lines generalizing seen with
  | nil => simp
  | cons l rest ih =>
    have active : ∃ ps, source l.1 l.2 = some ps ∧ ps.all (seen.contains ·) := by
      by_contra absent
      have skipped : acceptLine source seen l = seen := by
        unfold acceptLine
        split
        · rename_i ps selected
          exact ite_eq_right (fun allowed => absent ⟨ps,selected,allowed⟩)
        · rfl
      rw [List.foldl_cons,skipped] at ok
      have impossible := capacity source seen rest
      rw [ok] at impossible
      simp only [List.map_cons,List.length_append,List.length_cons,List.length_map] at impossible
      omega
    obtain ⟨ps,selected,enabled⟩ := active
    have next : acceptLine source seen l = seen ++ [l.1] := by
      simp only [acceptLine,selected,enabled,ite_true]
    have receive : acceptLine target seen (Prod.map id f l) = seen ++ [l.1] := by
      simp only [acceptLine,Prod.map_fst,Prod.map_snd,id_eq,maps _ _ _ selected,enabled,ite_true]
    rw [List.foldl_cons,next] at ok
    rw [List.map_cons,List.foldl_cons,receive]
    simpa using ih (seen ++ [l.1]) (by simpa using ok)

private theorem retained {C L M : Type} [DecidableEq C] (source : Rules C L)
    (target : Rules C M) (f : L → M)
    (maps : ∀ x l ps, source x l = some ps → target x (f l) = some ps)
    (claim : C) (lines : List (C × L))
    (ok : (established source lines == lines.map Prod.fst) && (established source lines).contains claim) :
    let moved := lines.map (Prod.map id f)
    (established target moved == moved.map Prod.fst) && (established target moved).contains claim := by
  obtain ⟨all,endAt⟩ := Bool.and_eq_true_iff.mp ok
  have complete := beq_iff_eq.mp all
  have kept : established target (lines.map (Prod.map id f)) = lines.map Prod.fst :=
    entries source target f maps [] lines complete
  have same : (lines.map (Prod.map id f)).map Prod.fst = lines.map Prod.fst := by
    rw [List.map_map]
    rfl
  dsimp only
  rw [kept,same]
  rw [complete] at endAt
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr rfl,endAt⟩

def move (lines : List (s.Claim × Option s.program.Label)) :
    List (r.program.Claim × Option r.program.Label) :=
  lines.map (Prod.map id (Option.map (s.program.readdress r.services address)))

theorem accepted (claim : s.Claim) (lines : List (s.Claim × Option s.program.Label))
    (ok : accepts s.program.system s.program.read [] claim lines)
    (maps : s.program.routes r.services address) :
    accepts r.program.system r.program.read [] claim (r.move address lines) := by
  let R := localRules s.program.system s.program.read []
  let S := localRules r.program.system r.program.read []
  let f := Option.map (s.program.readdress r.services address)
  have project : ∀ x l ps, R x l = some ps → S x (f l) = some ps := by
    rintro x (_|l) ps used
    · exact used
    · exact s.program.read_after _ _ maps _ _ _ used
  exact retained R S f project claim lines ok

/-- The issued batch can carry these very lines. Only service addresses
change, so no search for a different proof is needed to move the proof. -/
def packet (claim : s.Claim) (lines : List (s.Claim × Option s.program.Label))
    (ok : accepts s.program.system s.program.read [] claim lines) :
    { out : List (r.program.Claim × Option r.program.Label) //
      let F := (r.pairAction address stable).diagram free
      ∃ n, issue pair F sites (by simp [sites]) [0] start (fun _ => claim)
        (fun _ : Fin 1 => []) (fun _ => ()) n = some ⟨true,(fun i _ => leg i),fun _ => out⟩ } := by
  let F := (r.pairAction address stable).diagram free
  letI : ∀ i, DecidableEq ((F ⋙ systems).obj i).Judgment :=
    fun i => inferInstanceAs (DecidableEq (F.obj i).Claim)
  refine ⟨r.move address lines,?_⟩
  apply (Diagrams.issued_iff pair (F ⋙ systems) (code F) sites (by simp [sites]) [0] start
    (fun _ => claim) (fun _ : Fin 1 => []) (fun _ => ()) true (fun i _ => leg i) _).mpr
  exact ⟨inside,⟨route,certified _ _⟩,fun _ => r.accepted address claim lines ok stable⟩

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

set_option maxHeartbeats 1500000 in
/-- A proof at the first selection has an issued image at the other
one. The supplied generator is needed to reach that receiver. -/
theorem arrives (q : s.Claim) (ok : s.program.system.Holds q) :
    let F := (r.pairAction address stable).diagram free
    (∃ n batch,
      issue pair F sites (by simp [sites]) [0] start (fun _ => q)
        (fun _ : Fin 1 => []) (fun _ => ()) n =
        some ⟨true,(fun i _ => leg i),batch⟩) ∧
    Code.execute X a prior (Diagrams.receive (F ⋙ systems) sites start (fun _ => q)
      (fun _ : Fin 1 => []) (fun _ => ()) true (fun i _ => leg i)) := by
  let F := (r.pairAction address stable).diagram free
  let v : F.obj false ⟶ F.obj true := F.map next
  have run : Code.execute X a prior (Diagrams.receive (F ⋙ systems) sites start (fun _ => q)
      (fun _ : Fin 1 => []) (fun _ => ()) true (fun i _ => leg i)) := by
    apply (Code.executes X a prior _).mpr
    intro _
    exact (systems.map v).derives (Γ := fun _ => False) (fun _ h => h.elim) ok
  refine ⟨?_,run⟩
  apply (at_receiver X a prior pair F sites (by simp [sites]) [0] start (fun _ => q)
    (fun _ : Fin 1 => []) (fun _ => ()) true (fun i _ => leg i)).mpr
  exact ⟨inside,⟨route,certified _ _⟩,r.stage.issued,run⟩

#print axioms accepted
#print axioms packet
#print axioms addresses_iff
#print axioms free
#print axioms supported
#print axioms arrives

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Offer
