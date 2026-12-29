module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualObservationMaps

/-!
# Carrying a given proof

A proof is a list of lines. Each line is a hypothesis, or it applies one inference to claims that stand before it. To
carry a given proof along a map of claims, put in the place of each use of an inference a derivation of the image of its
conclusion from the images of its premises. The result is a proof at the receiver, with the images of the hypotheses and
in the same order (`accepts_carried`).

This is a statement about one proof. Only the inferences that this proof uses need an image, at the claims where they
are used (`has_images_iff`). A map can carry one proof and not another. If a use has no image, the given proof does not
arrive in this way. The claim can still have another proof at the receiver (`Controls.other_proof`), and a proof can
arrive though the map has no image for an inference that it does not use (`Controls.unused`).

For programs the evidence for a step, a run or a conversion consists of such proofs. It arrives with the same number of
steps and conversions, in the same order, if the map sends a step to a step (`Projection.given_evidence`). To find a new
proof at the receiver is another matter: `Projection.fresh` needs images for all inferences, and says nothing about the
lines.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RuleExecution

open Mettapedia.Computability

section Lines

variable {C L : Type} [DecidableEq C] (rules : Rules C L)

/-- Each line applies its label to claims that stand before it. -/
def Stands : List C → List (C × L) → Prop
  | _, [] => True
  | seen, (x, l) :: rest => (∃ ps, rules x l = some ps ∧ ∀ p ∈ ps, p ∈ seen) ∧ Stands (seen ++ [x]) rest

private theorem length_established (lines : List (C × L)) (seen : List C) :
    (lines.foldl (acceptLine rules) seen).length ≤ seen.length + lines.length := by
  induction lines generalizing seen with
  | nil => simp
  | cons line rest ih =>
    have one : (acceptLine rules seen line).length ≤ seen.length + 1 := by
      unfold acceptLine
      split
      · split <;> simp
      · simp
    have := ih (acceptLine rules seen line)
    simp only [List.foldl_cons, List.length_cons]
    omega

theorem stands_iff (seen : List C) (lines : List (C × L)) :
    lines.foldl (acceptLine rules) seen = seen ++ lines.map Prod.fst ↔ Stands rules seen lines := by
  induction lines generalizing seen with
  | nil => simp [Stands]
  | cons line rest ih =>
    obtain ⟨x, l⟩ := line
    have refused (stays : acceptLine rules seen (x, l) = seen) :
        ¬ (((x, l) :: rest).foldl (acceptLine rules) seen = seen ++ ((x, l) :: rest).map Prod.fst) := by
      intro same
      have size := congrArg List.length same
      have bound := length_established rules rest seen
      rw [List.foldl_cons, stays] at size
      simp only [List.length_append, List.length_map, List.length_cons] at size
      omega
    cases read : rules x l with
    | none =>
      have stays : acceptLine rules seen (x, l) = seen := by simp [acceptLine, read]
      exact iff_of_false (refused stays) (by simp [Stands, read])
    | some ps =>
      by_cases ready : ∀ p ∈ ps, p ∈ seen
      · have taken : acceptLine rules seen (x, l) = seen ++ [x] := by
          simp only [acceptLine, read]
          rw [ite_eq_left (List.all_eq_true.mpr fun p mem => List.contains_iff_mem.mpr (ready p mem))]
        rw [List.foldl_cons, taken, List.map_cons, show seen ++ (x :: rest.map Prod.fst) =
          (seen ++ [x]) ++ rest.map Prod.fst by simp, ih]
        simp only [Stands, read, Option.some.injEq, exists_eq_left']
        exact (and_iff_right ready).symm
      · have stays : acceptLine rules seen (x, l) = seen := by
          simp only [acceptLine, read]
          rw [ite_eq_right fun all => ready fun p mem => List.contains_iff_mem.mp (List.all_eq_true.mp all p mem)]
        refine iff_of_false (refused stays) ?_
        rintro ⟨⟨qs, same, all⟩, _⟩
        obtain rfl := Option.some.inj (read.symm.trans same)
        exact ready all

variable {rules}

omit [DecidableEq C] in
theorem Stands.append {seen : List C} {first last : List (C × L)} (one : Stands rules seen first)
    (two : Stands rules (seen ++ first.map Prod.fst) last) : Stands rules seen (first ++ last) := by
  induction first generalizing seen with
  | nil => simpa using two
  | cons line rest ih =>
    obtain ⟨x, l⟩ := line
    refine ⟨one.1, ih one.2 ?_⟩
    simpa using two

end Lines

section Carry

variable {S T : InferenceTheory.{0}} {L M : Type} [DecidableEq S.Judgment] [DecidableEq T.Judgment]
  (read : Rules S.Judgment L) (target : Rules T.Judgment M)

theorem accepts_iff_stands (hs : List S.Judgment) (goal : S.Judgment) (lines : List (S.Judgment × Option L)) :
    accepts S read hs goal lines ↔ Stands (localRules S read hs) [] lines ∧ goal ∈ lines.map Prod.fst := by
  unfold accepts established
  rw [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨same, there⟩
    exact ⟨(stands_iff _ _ _).mp (by simpa using same), by simpa [same] using there⟩
  · rintro ⟨stands, there⟩
    have same := (stands_iff _ _ _).mpr stands
    rw [List.nil_append] at same
    exact ⟨same, by rw [same]; exact List.contains_iff_mem.mpr there⟩

/-- The lines of a proof prove the claim of each of them. -/
theorem accepts_line {hs : List S.Judgment} {goal : S.Judgment} {lines : List (S.Judgment × Option L)}
    (given : accepts S read hs goal lines) {line : S.Judgment × Option L} (mem : line ∈ lines) :
    accepts S read hs line.1 lines :=
  (accepts_iff_stands read _ _ _).mpr
    ⟨((accepts_iff_stands read _ _ _).mp given).1, List.mem_map_of_mem mem⟩

variable (f : S.Judgment → T.Judgment) (image : S.Judgment → L → List (T.Judgment × Option M))

/-- What takes the place of one line. A hypothesis goes to its image. A use of an inference is replaced by the
derivation that is given for it. The lines that cite its premises are left out, since the images of the premises stand
before. -/
def lineImage : S.Judgment × Option L → List (T.Judgment × Option M)
  | (x, none) => [(f x, none)]
  | (x, some l) => (image x l).filter fun line => line.2.isSome

/-- The given proof, line by line at the receiver. -/
def carried (lines : List (S.Judgment × Option L)) : List (T.Judgment × Option M) := lines.flatMap (lineImage f image)

/-- Each use of an inference in this proof has an image. -/
def HasImages (lines : List (S.Judgment × Option L)) : Prop :=
  ∀ x l, (x, some l) ∈ lines → ∀ ps, read x l = some ps → accepts T target (ps.map f) (f x) (image x l)

variable {read target f image}

/-- A derivation from hypotheses can be continued after they have been shown. -/
private theorem uses {qs hs seen before : List T.Judgment} {lines : List (T.Judgment × Option M)}
    (stands : Stands (localRules T target qs) before lines) (old : ∀ c ∈ before, c ∈ seen)
    (shown : ∀ q ∈ qs, q ∈ seen) :
    Stands (localRules T target hs) seen (lines.filter fun line => line.2.isSome) ∧
      ∀ c ∈ lines.map Prod.fst, c ∈ seen ++ (lines.filter fun line => line.2.isSome).map Prod.fst := by
  induction lines generalizing before seen with
  | nil => exact ⟨trivial, by simp⟩
  | cons line rest ih =>
    obtain ⟨c, l⟩ := line
    obtain ⟨⟨ps, reads, ready⟩, later⟩ := stands
    cases l with
    | none =>
      have cited : c ∈ qs := by
        by_contra absent
        simp [localRules, absent] at reads
      obtain ⟨stands, there⟩ := ih later (seen := seen) (by
        intro d mem
        rcases List.mem_append.mp mem with mem | mem
        · exact old d mem
        · exact List.mem_singleton.mp mem ▸ shown c cited) shown
      have skipped : ((c, none) :: rest).filter (fun line : T.Judgment × Option M => line.2.isSome) =
          rest.filter fun line => line.2.isSome := by simp
      rw [skipped]
      refine ⟨stands, fun d mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_append_left _ (shown d cited)
      · exact there d mem
    | some m =>
      have kept : ((c, some m) :: rest).filter (fun line : T.Judgment × Option M => line.2.isSome) =
          (c, some m) :: rest.filter fun line => line.2.isSome := by simp
      rw [kept]
      obtain ⟨stands, there⟩ := ih later (seen := seen ++ [c]) (by
        intro d mem
        rcases List.mem_append.mp mem with mem | mem
        · exact List.mem_append_left _ (old d mem)
        · exact List.mem_append_right _ mem) fun q mem => List.mem_append_left _ (shown q mem)
      refine ⟨⟨⟨ps, reads, fun p mem => old p (ready p mem)⟩, stands⟩, fun d mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · simp
      · have here := there d mem
        simpa using here

private theorem carried_stands {hs before : List S.Judgment} {seen : List T.Judgment}
    {lines : List (S.Judgment × Option L)} (stands : Stands (localRules S read hs) before lines)
    (old : ∀ c ∈ before, f c ∈ seen) (images : HasImages read target f image lines) :
    Stands (localRules T target (hs.map f)) seen (carried f image lines) ∧
      ∀ c ∈ lines.map Prod.fst, f c ∈ seen ++ (carried f image lines).map Prod.fst := by
  induction lines generalizing before seen with
  | nil => exact ⟨trivial, by simp⟩
  | cons line rest ih =>
    obtain ⟨x, l⟩ := line
    obtain ⟨⟨ps, reads, ready⟩, later⟩ := stands
    have split : carried f image ((x, l) :: rest) = lineImage f image (x, l) ++ carried f image rest := rfl
    have first : Stands (localRules T target (hs.map f)) seen (lineImage f image (x, l)) ∧
        f x ∈ seen ++ (lineImage f image (x, l)).map Prod.fst := by
      cases l with
      | none =>
        have cited : x ∈ hs := by
          by_contra absent
          simp [localRules, absent] at reads
        refine ⟨⟨⟨[], ?_, by simp⟩, trivial⟩, by simp [lineImage]⟩
        simp [localRules, List.mem_map_of_mem (f := f) cited]
      | some l =>
        obtain ⟨given, goal⟩ := (accepts_iff_stands target _ _ _).mp (images x l List.mem_cons_self ps reads)
        obtain ⟨stands, there⟩ := uses (hs := hs.map f) (seen := seen) given (by simp) (by
          intro q mem
          obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
          exact old p (ready p inside))
        exact ⟨stands, there _ goal⟩
    obtain ⟨stands, there⟩ := ih later (seen := seen ++ (lineImage f image (x, l)).map Prod.fst) (by
      intro c mem
      rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ (old c mem)
      · exact List.mem_singleton.mp mem ▸ first.2) fun y m mem => images y m (List.mem_cons_of_mem _ mem)
    rw [split]
    refine ⟨first.1.append stands, fun c mem => ?_⟩
    rw [List.map_append, ← List.append_assoc]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact List.mem_append_left _ first.2
    · exact there c mem

/-- **A given proof arrives at the receiver, line by line,** if each use of an inference in it has an image. The images
of the hypotheses are the hypotheses there. -/
theorem accepts_carried {hs : List S.Judgment} {goal : S.Judgment} {lines : List (S.Judgment × Option L)}
    (given : accepts S read hs goal lines) (images : HasImages read target f image lines) :
    accepts T target (hs.map f) (f goal) (carried f image lines) := by
  obtain ⟨stands, there⟩ := (accepts_iff_stands read _ _ _).mp given
  obtain ⟨stands, all⟩ := carried_stands (seen := []) stands (by simp) images
  exact (accepts_iff_stands target _ _ _).mpr ⟨stands, by simpa using all goal there⟩

/-- **Which proofs can be carried.** Images for the uses in a proof can be given exactly when at each of them the
receiver derives the image of the conclusion from the images of the premises. -/
theorem has_images_iff (presents : Presents T target) (lines : List (S.Judgment × Option L)) :
    (∃ image, HasImages read target f image lines) ↔
      ∀ x l, (x, some l) ∈ lines → ∀ ps, read x l = some ps → T.Derives (· ∈ ps.map f) (f x) := by
  classical
  constructor
  · rintro ⟨image, all⟩ x l mem ps reads
    exact (accepts_iff T target presents _ _).mp ⟨_, all x l mem ps reads⟩
  · intro all
    have each (x : S.Judgment) (l : L) : ∃ w : List (T.Judgment × Option M), (x, some l) ∈ lines →
        ∀ ps, read x l = some ps → accepts T target (ps.map f) (f x) w := by
      by_cases used : (x, some l) ∈ lines ∧ (read x l).isSome
      · obtain ⟨mem, some⟩ := used
        obtain ⟨ps, reads⟩ := Option.isSome_iff_exists.mp some
        obtain ⟨w, ok⟩ := (accepts_iff T target presents _ _).mpr (all x l mem ps reads)
        exact ⟨w, fun _ qs same => Option.some.inj (reads.symm.trans same) ▸ ok⟩
      · exact ⟨[], fun mem ps reads => (used ⟨mem, by simp [reads]⟩).elim⟩
    choose image ok using each
    exact ⟨image, fun x l mem ps reads => ok x l mem ps reads⟩

/-- Then the claim has a proof at the receiver. The converse fails, see `Controls.other_proof`. -/
theorem provable_of_images (presents : Presents T target) {hs : List S.Judgment} {goal : S.Judgment}
    {lines : List (S.Judgment × Option L)} (given : accepts S read hs goal lines)
    (images : HasImages read target f image lines) : T.Derives (· ∈ hs.map f) (f goal) :=
  (accepts_iff T target presents _ _).mp ⟨_, accepts_carried given images⟩

end Carry

namespace Controls

/-- The claim `goal` follows from `middle`, which needs nothing. A receiver has a shorter proof of `goal`, or drops
an inference that is not used. -/
inductive Claim where
  | middle
  | goal
  | unused
  deriving DecidableEq

/-- The inferences of the source, one label for each claim. -/
def source : Rules Claim Unit
  | .middle, _ => some []
  | .goal, _ => some [.middle]
  | .unused, _ => some []

/-- The receiver shows `goal` at once and does not know `middle`. -/
def direct : Rules Claim Unit
  | .goal, _ => some []
  | _, _ => none

/-- The receiver has the inferences of the source but for the one that the proof does not use. -/
def without : Rules Claim Unit
  | .unused, _ => none
  | x, l => source x l

/-- The rules as a theory. -/
def theory (rules : Rules Claim Unit) : InferenceTheory where
  Judgment := Claim
  rule x ps := ∃ l, rules x l = some ps

instance (rules : Rules Claim Unit) : DecidableEq (theory rules).Judgment := inferInstanceAs (DecidableEq Claim)

theorem presents (rules : Rules Claim Unit) : Presents (theory rules) rules := fun _ _ => Iff.rfl

/-- The given proof, in two lines. -/
def given : List (Claim × Option Unit) := [(.middle, some ()), (.goal, some ())]

theorem given_accepted : accepts (theory source) source [] .goal given := by decide

/-- What is derived is a hypothesis or the conclusion of an inference. -/
private theorem derived_by {rules : Rules Claim Unit} {hs : Claim → Prop} {x : Claim}
    (derived : (theory rules).Derives hs x) : hs x ∨ ∃ l ps, rules x l = some ps := by
  change (theory rules).Judgment at x
  induction derived with
  | hyp there => exact .inl there
  | infer use _ _ => obtain ⟨l, reads⟩ := use; exact .inr ⟨l, _, reads⟩

/-- **The claim has another proof at the receiver, but the given proof does not arrive.** Its first line has no
image. -/
theorem other_proof :
    (theory direct).Holds .goal ∧
      ¬ ∃ image, HasImages (S := theory source) (T := theory direct) source direct id image given := by
  refine ⟨.infer (ps := []) ⟨(), rfl⟩ (by simp), ?_⟩
  rintro ⟨image, all⟩
  have none := (accepts_iff (theory direct) direct (presents direct) _ _).mp
    ⟨_, all .middle () List.mem_cons_self [] rfl⟩
  rcases derived_by none with no | ⟨_, _, reads⟩
  · exact List.not_mem_nil no
  · cases reads

/-- **The given proof arrives although one inference of the source has no image**, because it does not use it. -/
theorem unused :
    (∃ image, HasImages (S := theory source) (T := theory without) source without id image given) ∧
      ¬ (theory without).Holds .unused := by
  constructor
  · refine (has_images_iff (S := theory source) (T := theory without) (f := id) (presents without) given).mpr ?_
    intro x l mem ps reads
    have used : x = Claim.middle ∨ x = Claim.goal := by
      rcases List.mem_cons.mp mem with same | mem
      · exact .inl (congrArg Prod.fst same)
      · exact .inr (congrArg Prod.fst (List.mem_singleton.mp mem))
    refine .infer (ps := ps) ⟨l, ?_⟩ fun p inside => .hyp (List.mem_map.mpr ⟨p, inside, rfl⟩)
    rcases used with rfl | rfl <;> exact reads
  · intro holds
    rcases derived_by holds with no | ⟨_, _, reads⟩
    · exact no
    · cases reads

end Controls

end Mettapedia.GSLT.Compilation.Correctness.RuleExecution

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open IndexedOperational
open IndexedOperational.OperationalColimits (Test)
open RuleExecution (accepts carried HasImages accepts_carried)

namespace Program

variable (P : Program)

/-- The proofs that stand in the evidence for a conversion. -/
def conversionProofs (w : P.Conversion) : List P.Packet := w.map Prod.fst

/-- The proofs that stand in the evidence for one step. -/
def actionProofs (w : P.Action) : List P.Packet :=
  P.conversionProofs w.before ++ w.central :: P.conversionProofs w.after

/-- The proofs that stand in the evidence for an observation. -/
def proofs : (t : Test) → P.Evidence t → List P.Packet
  | .same, _ => []
  | .equivalent, w => P.conversionProofs w
  | .contraction, w => P.actionProofs w
  | .reach, ws => ws.flatMap P.actionProofs
  | .modulo, (_, ws, w) => ws.flatMap P.actionProofs ++ P.conversionProofs w

end Program

namespace Projection

variable {A B : Submission} (f : Projection A B) (image : A.Claim → A.program.Label → B.program.code.Lines)

/-- A given proof with its claim, at the receiver. -/
def packetAt (p : A.program.Packet) : B.program.Packet := (f.claim p.1, carried f.claim image p.2)

def conversionAt (w : A.program.Conversion) : B.program.Conversion := w.map (Prod.map (f.packetAt image) id)

def actionAt (w : A.program.Action) : B.program.Action :=
  ⟨f.point w.start, f.point w.left, f.point w.right, f.point w.finish, f.conversionAt image w.before,
    f.packetAt image w.central, f.conversionAt image w.after⟩

/-- The given evidence at the receiver. The steps and conversions keep their number and their order. -/
def evidenceAt : (t : Test) → A.program.Evidence t → B.program.Evidence t
  | .same, _ => ()
  | .equivalent, w => f.conversionAt image w
  | .contraction, w => f.actionAt image w
  | .reach, ws => ws.map (f.actionAt image)
  | .modulo, (z, ws, w) => (f.point z, ws.map (f.actionAt image), f.conversionAt image w)

/-- Each inference used in these proofs has an image at the receiver. -/
def Carries (ps : List A.program.Packet) : Prop :=
  ∀ p ∈ ps, HasImages (S := A.program.system) (T := B.program.system) A.program.read B.program.read f.claim image p.2

variable {f image}

theorem packet_checked {p : A.program.Packet} (given : A.program.checked p) (ok : f.Carries image [p]) :
    B.program.checked (f.packetAt image p) :=
  accepts_carried (S := A.program.system) (T := B.program.system) (hs := []) given (ok p List.mem_cons_self)

private theorem follows_image {X Y Q R : Type} [DecidableEq X] [DecidableEq Y] (before : Q → PathPremises.Shape X)
    (after : R → PathPremises.Shape Y) (send : Q → R) (point : X → Y)
    (steps : ∀ q x y, PathPremises.step before q = some (x, y) →
      PathPremises.step after (send q) = some (point x, point y)) (qs : List Q) (x y : X)
    (ok : PathPremises.follows before x y qs) :
    PathPremises.follows after (point x) (point y) (qs.map send) := by
  induction qs generalizing x with
  | nil => exact decide_eq_true (congrArg point (of_decide_eq_true ok))
  | cons q qs ih =>
    rw [PathPremises.follows] at ok
    split at ok
    · cases ok
    · rename_i a z seen
      obtain ⟨same, rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain rfl := of_decide_eq_true same
      rw [List.map_cons, PathPremises.follows, steps q _ _ seen]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, ih z rest⟩

theorem conversion_given {x y : A.program.State} {w : A.program.Conversion} (given : A.program.converts x y w)
    (ok : f.Carries image (A.program.conversionProofs w)) :
    B.program.converts (f.point x) (f.point y) (f.conversionAt image w) := by
  obtain ⟨chain, all⟩ := Bool.and_eq_true_iff.mp given
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · refine follows_image _ _ _ f.point ?_ w x y chain
    rintro ⟨p, back⟩ s t seen
    have law {a b : A.program.State} (e : A.program.view p.1 = .equation a b) :
        B.program.view (f.claim p.1) = .equation (f.point a) (f.point b) :=
      (B.program.view_equation ..).mpr (f.law p.1 a b ((A.program.view_equation ..).mp e))
    unfold PathPremises.step PathConversion.directed Program.inspect at seen ⊢
    simp only [Prod.map, packetAt, id_eq] at seen ⊢
    cases e : A.program.view p.1 with
    | equation a b =>
      rw [e] at seen
      rw [law e]
      cases back <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at seen ⊢ <;>
        exact ⟨congrArg f.point seen.1, congrArg f.point seen.2⟩
    | _ => rw [e] at seen; cases seen
  · refine List.all_eq_true.mpr fun r mem => ?_
    obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
    refine packet_checked (List.all_eq_true.mp all p inside) fun q here => ?_
    obtain rfl := List.mem_singleton.mp here
    exact ok _ (List.mem_map_of_mem inside)

theorem action_given (one : f.preservesSteps) {w : A.program.Action} (given : A.program.fires w)
    (ok : f.Carries image (A.program.actionProofs w)) : B.program.fires (f.actionAt image w) := by
  simp only [Program.fires, Bool.and_eq_true, decide_eq_true_eq] at given ⊢
  obtain ⟨⟨left, step, proof⟩, right⟩ := given
  refine ⟨⟨conversion_given left fun p mem => ok p (List.mem_append_left _ mem), ?_,
    packet_checked proof fun q here => ?_⟩, conversion_given right fun p mem =>
      ok p (List.mem_append_right _ (List.mem_cons_of_mem _ mem))⟩
  · exact (B.program.view_step ..).mpr (one w.central.1 w.left w.right ((A.program.view_step ..).mp step))
  · obtain rfl := List.mem_singleton.mp here
    exact ok _ (List.mem_append_right _ List.mem_cons_self)

theorem run_given (one : f.preservesSteps) {x y : A.program.State} {ws : List A.program.Action}
    (given : A.program.runs x y ws) (ok : f.Carries image (ws.flatMap A.program.actionProofs)) :
    B.program.runs (f.point x) (f.point y) (ws.map (f.actionAt image)) := by
  obtain ⟨chain, all⟩ := Bool.and_eq_true_iff.mp given
  refine Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr fun v mem => ?_⟩
  · refine follows_image _ _ _ f.point ?_ ws x y chain
    intro w s t seen
    simp only [PathPremises.step, Program.edge, Option.some.injEq, Prod.mk.injEq] at seen ⊢
    exact ⟨congrArg f.point seen.1, congrArg f.point seen.2⟩
  · obtain ⟨w, inside, rfl⟩ := List.mem_map.mp mem
    exact action_given one (List.all_eq_true.mp all w inside) fun p here =>
      ok p (List.mem_flatMap.mpr ⟨w, inside, here⟩)

/-- **Given evidence for a step, a run or a conversion arrives at the receiver**, if the map sends a step to a step and
each inference used in the evidence has an image. -/
theorem given_evidence (one : f.preservesSteps) {t : Test} {x y : A.program.State} {w : A.program.Evidence t}
    (given : A.program.verify x y t w) (ok : f.Carries image (A.program.proofs t w)) :
    B.program.verify (f.point x) (f.point y) t (f.evidenceAt image t w) := by
  cases t with
  | same => exact decide_eq_true (congrArg f.point (of_decide_eq_true given))
  | equivalent => exact conversion_given given ok
  | contraction =>
    obtain ⟨ends, fires⟩ := Bool.and_eq_true_iff.mp given
    obtain ⟨first, last⟩ := of_decide_eq_true ends
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨congrArg f.point first, congrArg f.point last⟩,
      action_given one fires ok⟩
  | reach => exact run_given one given ok
  | modulo =>
    obtain ⟨z, ws, w⟩ := w
    obtain ⟨run, last⟩ := Bool.and_eq_true_iff.mp given
    exact Bool.and_eq_true_iff.mpr ⟨run_given one run fun p mem => ok p (List.mem_append_left _ mem),
      conversion_given last fun p mem => ok p (List.mem_append_right _ mem)⟩

/-- An accepted arrow has an image for every inference, so it carries every given proof. -/
theorem all_carried (f : Projection A B) :
    ∃ image : A.Claim → A.program.Label → B.program.code.Lines, ∀ ps, f.Carries image ps := by
  classical
  have each (x : A.Claim) (l : A.program.Label) : ∃ w : B.program.code.Lines, ∀ ps, A.program.read x l = some ps →
      accepts B.program.system B.program.read (ps.map f.claim) (f.claim x) w := by
    cases reads : A.program.read x l with
    | none => exact ⟨[], nofun⟩
    | some ps =>
      obtain ⟨w, ok⟩ := f.images x l ps reads
      exact ⟨w, fun qs same => Option.some.inj same ▸ ok⟩
  choose image ok using each
  exact ⟨image, fun _ _ _ x l _ ps reads => ok x l ps reads⟩

end Projection

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
