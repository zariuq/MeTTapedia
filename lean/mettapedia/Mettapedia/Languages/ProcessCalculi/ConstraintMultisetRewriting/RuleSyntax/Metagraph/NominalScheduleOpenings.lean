module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleExchange
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveSwapCertificate

/-! # Replay a certified schedule using the target allocator's actual openings
Each target item cites the original choice of rule, concrete occurrences
and collected witnesses. Only its schema opening can differ. Compare the
opened terms at those corresponding choices, not in allocator order.
One permutation must also fix the entry and caller and respect any earlier
name correspondence. No generated name is compared by spelling alone. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleOpenings
open Mettapedia.Logic.LP
open UnificationRenaming (rename)
open FiniteOpeningObservation (World Event FO image opening renamed)
open OneFrame (frames Terms)
open NominalFiringRuns (Relative EnabledRun finish)
open NominalScheduleExchange (word fire test)
variable {σ : LPSignature} {I O : Type} [DecidableEq O] {P : Program (Terms (Term σ))}
variable (events : I → Event σ O P)

abbrev Request (σ : LPSignature) (I : Type) := I × Subst σ
abbrev History (σ : LPSignature) := List (σ.vars × σ.vars)

def oldFields (r : Request σ I) := image (events r.1) (events r.1).opening
def newFields (r : Request σ I) := image (events r.1) r.2
def Fits (p : Equiv.Perm σ.vars) (rs : List (Request σ I)) :=
  ∀ r ∈ rs, (oldFields events r).map (rename p) = newFields events r

def Earlier (p : Equiv.Perm σ.vars) (old : History σ) := ∀ pair ∈ old, p pair.1 = pair.2

omit [DecidableEq O] in
private theorem fields_iff (p : Equiv.Perm σ.vars) (rs : List (Request σ I)) :
    (rs.flatMap (oldFields events)).map (rename p) = rs.flatMap (newFields events) ↔ Fits events p rs := by
  induction rs with
  | nil => simp [Fits]
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.map_append]
    have width : ((oldFields events r).map (rename p)).length = (newFields events r).length := by
      simp [oldFields,newFields,image]
    constructor
    · intro eq a member
      rcases List.mem_cons.mp member with rfl | inTail
      · exact List.append_inj_left eq width
      · exact (ih.mp (List.append_inj_right eq width)) a inTail
    · intro all
      have tail := ih.mpr (fun x mem => all x (List.mem_cons_of_mem _ mem))
      rw [all _ List.mem_cons_self,tail]

def leftNames (h : History σ) : List (Term σ) := h.map (fun x => .var x.1)
def rightNames (h : History σ) : List (Term σ) := h.map (fun x => .var x.2)
private theorem earlier_iff (p : Equiv.Perm σ.vars) (h : History σ) :
    (leftNames h).map (rename p) = rightNames h ↔ Earlier p h := by
  simp [leftNames,rightNames,List.map_map,List.map_inj_left,Function.comp_def,Earlier]

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
def alignOn (fixed : Finset σ.vars) (old : History σ) (rs : List (Request σ I)) :=
  ProtectedTermVariants.align fixed
    (leftNames old ++ rs.flatMap (oldFields events)) (rightNames old ++ rs.flatMap (newFields events))

def align (s : FiniteOpeningObservation.World σ O) (caller : Finset σ.vars) (old : History σ) (rs : List (Request σ I)) :=
  alignOn events (ProtectedTermVariants.protectedNames s caller) old rs

omit [DecidableEq O] [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem aligned_iff (p : Equiv.Perm σ.vars) (old : History σ) (rs : List (Request σ I)) :
    (leftNames old ++ rs.flatMap (oldFields events)).map (rename p) =
      rightNames old ++ rs.flatMap (newFields events) ↔ Earlier p old ∧ Fits events p rs := by
  rw [List.map_append,← earlier_iff,← fields_iff]
  exact ⟨fun h => List.append_inj h (by simp [leftNames,rightNames]),fun ⟨l,r⟩ => by rw [l,r]⟩

omit [DecidableEq O] in
theorem observes_on {F old rs moves} (ok : alignOn events F old rs = some moves) :
    let p := NameAlignment.perm moves
    NameAlignment.Fixes p F ∧ Earlier p old ∧ Fits events p rs := by
  obtain ⟨same,fixed⟩ := ProtectedTermVariants.sound _ _ _ ok
  exact ⟨fixed,(aligned_iff ..).mp same⟩

omit [DecidableEq O] in
theorem observes {s : FiniteOpeningObservation.World σ O} {caller old rs moves}
    (ok : align events s caller old rs = some moves) :
    let p := NameAlignment.perm moves
    NameAlignment.Fixes p (ProtectedTermVariants.protectedNames s caller) ∧ Earlier p old ∧ Fits events p rs :=
  observes_on events ok

omit [DecidableEq O] in
theorem alignment_exact (s : FiniteOpeningObservation.World σ O) (caller : Finset σ.vars)
    (old : History σ) (rs : List (Request σ I)) :
    (align events s caller old rs).isSome = true ↔ ∃ p : Equiv.Perm σ.vars,
      NameAlignment.Fixes p (ProtectedTermVariants.protectedNames s caller) ∧ Earlier p old ∧ Fits events p rs := by
  rw [align,alignOn,ProtectedTermVariants.exact_alignment]
  exact exists_congr fun p => by rw [aligned_iff,and_comm]

def actual (rs : List (Request σ I)) := rs.map (fun r => (opening (events r.1) r.2).firing)

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
/-- The target suffix is supplied by its allocator. Agreement only on
terms actually used by each rule suffices; there is no equality premise
about substitution functions, enabledness of the target or its result. -/
theorem actual_run (p : Equiv.Perm σ.vars) (s t : FiniteOpeningObservation.World σ O) (rs : List (Request σ I))
    (start : Relative (Scope.permutation p) s t) (fits : Fits events p rs) :
    (EnabledRun s (word events (rs.map Prod.fst)) ↔ EnabledRun t (actual events rs)) ∧
      (EnabledRun s (word events (rs.map Prod.fst)) →
        Relative (Scope.permutation p) (finish s (word events (rs.map Prod.fst))) (finish t (actual events rs))) := by
  induction rs generalizing s t with
  | nil => exact ⟨Iff.rfl,fun _ => start⟩
  | cons r rs ih =>
    let m := events r.1
    let π := Scope.permutation (sig:=σ) p
    have images : image m (renamed p m).opening = image m r.2 :=
      (FiniteOpeningObservation.renamed_image p m).trans (fits r List.mem_cons_self)
    obtain ⟨adm,out⟩ := FiniteOpeningObservation.replace_opening t m _ _ images
    have head : m.firing.Admits (frames (FO σ)) s ↔ (opening m r.2).firing.Admits (frames (FO σ)) t :=
      (NominalFiringRuns.admission π start m.firing).trans adm
    have next (go : m.firing.Admits (frames (FO σ)) s) :
        Relative π (GuardedNameExchange.after_ s m) (GuardedNameExchange.after_ t (opening m r.2)) := by
      rw [GuardedNameExchange.after_,GuardedNameExchange.after_,← out]
      exact NominalFiringRuns.transport π start m.firing go
    have rest : Fits events p rs := fun a h => fits a (List.mem_cons_of_mem _ h)
    constructor
    · constructor
      · rintro ⟨go,later⟩; exact ⟨head.mp go,(ih _ _ (next go) rest).1.mp later⟩
      · rintro ⟨go,later⟩; exact ⟨head.mpr go,(ih _ _ (next (head.mpr go)) rest).1.mpr later⟩
    · rintro ⟨go,later⟩; exact (ih _ _ (next go) rest).2 later

variable [DecidableEq I] [Nontrivial (Term σ)]

/-- Check the original execution even for an empty swap list. Endpoints
which both refuse are not a successful schedule comparison. -/
def verify (s : FiniteOpeningObservation.World σ O) (caller : Finset σ.vars) (old : History σ)
    (source : List I) (swaps : List Nat) (target : List (Request σ I)) :=
  if (JointRound.run (fire events) s source).isSome &&
      decide (PrefixExchange.liveCertificate (fire events) (NominalScheduleExchange.checkPair events) s source swaps = some (target.map Prod.fst)) then
    align events s caller old target else none

omit [Nontrivial (Term σ)] in
theorem verify_spec (s : FiniteOpeningObservation.World σ O) (caller : Finset σ.vars) (old : History σ)
    (source : List I) (swaps : List Nat) (target : List (Request σ I)) :
    verify events s caller old source swaps target =
      if (JointRound.run (fire events) s source).isSome &&
          decide (PrefixExchange.certificate (test events s) source swaps = some (target.map Prod.fst)) then
        align events s caller old target else none := by
  unfold verify test
  rw [PrefixExchange.live_certificate_eq]

theorem verified {s : FiniteOpeningObservation.World σ O} {caller old source swaps target moves}
    (ok : verify events s caller old source swaps target = some moves) :
    let p := NameAlignment.perm moves
    let left := finish s (word events source)
    let right := finish s (actual events target)
    EnabledRun s (word events source) ∧ EnabledRun s (actual events target) ∧ Earlier p old ∧
      NameAlignment.Fixes p (ProtectedTermVariants.protectedNames s caller) ∧ Relative (Scope.permutation p) left right ∧
      ∀ tail : List (NominalFiringRuns.Event (FO σ) O P),
        (EnabledRun left tail ↔ EnabledRun right (tail.map (Scope.renameFiring (Scope.permutation p)))) ∧
        (EnabledRun left tail → Relative (Scope.permutation p) (finish left tail)
          (finish right (tail.map (Scope.renameFiring (Scope.permutation p))))) := by
  rw [verify_spec] at ok
  split at ok
  · rename_i checks
    obtain ⟨ran,path⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨_,out⟩ := Option.isSome_iff_exists.mp ran
    have legal := ((NominalScheduleExchange.execution events ..).mp out).1
    obtain ⟨permutes,ending⟩ := NominalScheduleExchange.reached events
      ((PrefixExchange.certificate_exact ..).mp ⟨swaps,of_decide_eq_true path⟩) legal
    obtain ⟨fixed,earlier,fields⟩ := observes events ok
    let p := NameAlignment.perm moves
    let π := Scope.permutation (sig:=σ) p
    have identical : Relative π s s := NominalFiringRuns.fixed π (ProtectedTermVariants.entry_fixed s caller _ fixed)
    obtain ⟨adm,transport⟩ := actual_run events p s s target identical fields
    have final_ := (NominalFiringRuns.renamed π ending).trans (transport permutes)
    exact ⟨legal,adm.mp permutes,earlier,fixed,final_,NominalFiringRuns.run π final_⟩
  · cases ok

/-- Completeness is relative to the certified swaps and the observed
openings. Mere equality of endpoints is deliberately not the criterion. -/
theorem certifiable (s : FiniteOpeningObservation.World σ O) (caller : Finset σ.vars) (old : History σ)
    (source : List I) (target : List (Request σ I)) :
    (∃ swaps moves, verify events s caller old source swaps target = some moves) ↔
      EnabledRun s (word events source) ∧
      PrefixExchange.Reach (test events s) source (target.map Prod.fst) ∧
      ∃ p : Equiv.Perm σ.vars, NameAlignment.Fixes p (ProtectedTermVariants.protectedNames s caller) ∧
        Earlier p old ∧ Fits events p target := by
  constructor
  · rintro ⟨swaps,moves,yes⟩
    rw [verify_spec] at yes
    split at yes
    · rename_i check_
      obtain ⟨hasRun,path⟩ := Bool.and_eq_true_iff.mp check_
      obtain ⟨_,ran⟩ := Option.isSome_iff_exists.mp hasRun
      exact ⟨((NominalScheduleExchange.execution events ..).mp ran).1,
        (PrefixExchange.certificate_exact ..).mp ⟨swaps,of_decide_eq_true path⟩,
        (alignment_exact events ..).mp (Option.isSome_iff_exists.mpr ⟨_,yes⟩)⟩
    · cases yes
  · rintro ⟨legal,path,match_⟩
    obtain ⟨swaps,good⟩ := (PrefixExchange.certificate_exact ..).mpr path
    obtain ⟨moves,ok⟩ := Option.isSome_iff_exists.mp ((alignment_exact events ..).mpr match_)
    have ran := (NominalScheduleExchange.execution events s _ source).mpr ⟨legal,rfl⟩
    exact ⟨swaps,moves,by simp [verify_spec,ran,good,ok]⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleOpenings

