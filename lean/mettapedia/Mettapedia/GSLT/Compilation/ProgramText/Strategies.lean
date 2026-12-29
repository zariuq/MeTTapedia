module

public import Mettapedia.GSLT.Compilation.ProgramText.Cancellation
public import Mettapedia.GSLT.Compilation.ProgramText.Conservativity
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Strategies
import Mettapedia.Tools.KernelReflexivity

/-!
# Explicit ordered release in the scoped transform language

The selector uses a single contextual variable in
`(take (go $q) $q) (make (* $q))`. The two tickets for successive
transforms have the same shape. The first is supplied initially and
the second is made by the selected transform on success.

The quotation of an executable description is always inert. The
qualification about the description matters since `@ (* n)` is `n`.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.Scoped.Scheduling

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Reflection.Acting
open RuleSyntax.Reflection.Acting.Strategy (Protocol)
open RuleSyntax.Contextual (Terms declarations)
open Interface.Frames (Frame)

/-- One selector at each arity, including arities under binders. -/
def protocol (Γ : Ctx sig) : Protocol sig Γ () where
  action := action
  subst := fun _ _ => rfl
  language := language
  go := unary "go"
  quote := quotation
  activate := activation
  go_subst := fun _ _ => rfl
  quote_subst := fun _ _ => rfl
  activate_subst := fun _ _ => rfl
  injective := fun h => ((pair_equal _ _ _ _).mp h).2
  congr := activation_congr
  cancel := activation_after_substitution

abbrev controller := protocol []
abbrev Offer := controller.Offer

def offer (tree : Term sig [] ()) (m : Mode) (r : ScopedRule)
    (canon : Canonical tree) (accepted : decode tree = some (m,r)) : Offer :=
  ⟨tree,description tree m r,⟨tree,m,r,canon,accepted,rfl⟩,fun _ => rfl⟩

/-- Only the outer chain of inverse operations is relevant for
distinguishing a quoted value from an executable description. -/
private inductive Outer where
  | quote (x : Outer)
  | drop (x : Outer)
  | other

private def outer : Form → Outer
  | .quote x => .quote (outer x)
  | .drop x => .drop (outer x)
  | _ => .other

private def push : Outer → Outer
  | .drop x => x
  | x => .quote x

private def pull : Outer → Outer
  | .quote x => x
  | x => .drop x

private theorem outer_quote (x : Form) : outer (quoteForm x) = push (outer x) := by
  cases x <;> rfl

private theorem outer_drop (x : Form) : outer (dropForm x) = pull (outer x) := by
  cases x <;> rfl

private theorem outer_meaning {Γ : Ctx sig} {k : sig.Srt} :
    ∀ x : Term sig Γ k, outer (shape x) = outer (meaning x)
  | .var _ | .op (.symbol _) _ | .op (.literal _) _ => rfl
  | .op .lambda (.cons _ _) | .op (.tuple _) _ => rfl
  | .op (.test _) (.cons _ (.cons _ _)) => rfl
  | .op .quote (.cons x _) => by
    change outer (quoteForm (shape x)) = outer (quoteForm (meaning x))
    rw [outer_quote,outer_quote,outer_meaning x]
  | .op .drop (.cons x _) => by
    change outer (dropForm (shape x)) = outer (dropForm (meaning x))
    rw [outer_drop,outer_drop,outer_meaning x]

variable {tree : Term sig [] ()} {m : Mode} {r : ScopedRule} {a b : Frame sig}

private theorem active_head (h : decode tree = some (m,r)) : outer (meaning tree) = .other := by
  erw [← outer_meaning]
  unfold decode at h
  generalize shape tree = x at *
  cases x <;> first | rfl | contradiction

private theorem active_symbol (h : decode tree = some (m,r)) :
    Legacy.candidate (meaning tree) = true := by
  erw [← Legacy.candidate_meaning]
  by_contra opposite
  have failure := Legacy.no_reading (shape tree) (Bool.eq_false_iff.mpr opposite)
  exact absurd h (by unfold decode; rw [failure]; simp)

private theorem active_at (p : Offer) : outer (meaning p.tree) = .other ∧
    Legacy.candidate (meaning p.tree) = true := by
  obtain ⟨y,m,r,_,h,defined⟩ := p.read
  have eq := p.denotes (frame [])
  rw [← defined] at eq
  have same := HigherOrder.atom_injective (sort := ()) (frame [])
    (show HigherOrder.atom y (frame []) = HigherOrder.atom p.tree (frame []) from eq)
  rw [← same]
  exact ⟨active_head h,active_symbol h⟩

private theorem held_at (p : Offer) (σ : Assignment a.arity (frame []).arity) :
    image (instantiateObservation σ (p.held a)) = ([], quoteForm (meaning p.tree)) := by
  have stable : instantiateObservation σ (p.held a) = p.held (frame []) := p.held_at σ
  rw [stable]
  change ([],quoteForm (meaning (project (Rigid.includeTerm (frame []).arity p.tree)))) = _
  erw [project_rigid]

private theorem go_at (x : Under a []) (σ : Assignment a.arity (frame []).arity) :
    image (instantiateObservation σ (observe (unary "go" x))) =
      ([],Form.list [.sym "go",atPoint σ x]) := rfl

/-- No executable code can itself be mistaken for a request. -/
theorem separate (p : Offer) : Protocol.Separate p := by
  intro b x same
  rw [p.denotes] at same
  have eq : image (instantiateObservation (point b) (observe (unary "go" x))) =
      image (instantiateObservation (point b) (HigherOrder.atom p.tree b)) := same (point b)
  rw [go_at,closed_image] at eq
  have head := (active_at p).2
  rw [← (Prod.mk.inj eq).2] at head
  contradiction

theorem quote_inert (p : Offer) (a : Frame sig) (t : Transform action) (read : t ∈ language.reads) :
    ¬ action.E (t.atom a) (p.held a) := by
  obtain ⟨x,m,r,_,h,rfl⟩ := read
  intro same
  have eq : image (instantiateObservation (point a) (HigherOrder.atom x a)) =
      image (instantiateObservation (point a) (p.held a)) := same (point a)
  rw [held_at,closed_image] at eq
  have shape' := active_head h
  rw [(Prod.mk.inj eq).2,outer_quote,(active_at p).1] at shape'
  contradiction

theorem quote_quiet (p : Offer) (a : Frame sig) (x : Under a []) :
    ¬ action.E (observe (unary "go" x)) (p.held a) := by
  intro same
  have eq : image (instantiateObservation (point a) (observe (unary "go" x))) =
      image (instantiateObservation (point a) (p.held a)) := same (point a)
  rw [go_at,held_at] at eq
  have outer' := congrArg outer (Prod.mk.inj eq).2
  rw [outer_quote,(active_at p).1] at outer'
  contradiction

theorem ticket_inert (p : Offer) (a : Frame sig) (t : Transform action) (read : t ∈ language.reads) :
    ¬ action.E (t.atom a) (p.ticket a) := by
  obtain ⟨x,m,r,_,h,rfl⟩ := read
  intro same
  have eq : image (instantiateObservation (point a) (HigherOrder.atom x a)) =
      image (instantiateObservation (point a) (observe (unary "go" (p.name a)))) := same (point a)
  rw [go_at,closed_image] at eq
  have head := active_symbol h
  rw [(Prod.mk.inj eq).2] at head
  contradiction


def token (x : String) : Strategy.Resource action where
  label := fun a => observe (symbol (a := a) (Γ := []) x)
  closed := fun _ => rfl

theorem token_inert (x : String) (plain : Legacy.reserved x = false)
    (a : Frame sig) (t : Transform action) (read : t ∈ language.reads) :
    ¬ action.E (t.atom a) ((token x).label a) := by
  obtain ⟨y,m,r,_,h,rfl⟩ := read
  intro same
  have eq : image (instantiateObservation (point a) (HigherOrder.atom y a)) =
      ([],Form.sym x) := same (point a)
  rw [closed_image] at eq
  have head := active_symbol h
  rw [(Prod.mk.inj eq).2] at head
  exact Bool.false_ne_true (plain.symm.trans head)

theorem token_quiet (name : String) (a : Frame sig) (x : Under a []) :
    ¬ action.E (observe (unary "go" x)) ((token name).label a) := by
  intro same
  have eq : image (instantiateObservation (point a) (observe (unary "go" x))) =
      ([],Form.sym name) := same (point a)
  rw [go_at] at eq
  exact nomatch (Prod.mk.inj eq).2

/-- A menu may contain any number of quoted transforms and ordinary
tokens, including repeated copies with different identities. -/
inductive Item (a : Frame sig) : Terms sig a → Prop where
  | held (p : Offer) : Item a (p.held a)
  | data (x : String) (plain : Legacy.reserved x = false) : Item a ((token x).label a)

variable {O : Type} {s : RuleSyntax.State (Terms sig) O} {p q : Offer} {i j l o : O}

theorem Item.idle (h : Item s.frame (s.label i)) :
    controller.Inert s i ∧ controller.Quiet s i := by
  generalize eq : s.label i = x at h
  cases h with
  | held p =>
    constructor
    · intro b σ _ t read
      rw [eq,p.held_at]
      exact quote_inert p b t read
    · intro b σ _ y
      rw [eq,p.held_at]
      exact quote_quiet p b y
  | data x plain =>
    constructor
    · intro b σ _ t read
      rw [eq]
      exact token_inert x plain b t read
    · intro b σ _ y
      rw [eq]
      exact token_quiet x b y

theorem prepared (go : s.label i = p.ticket s.frame)
    (menu : ∀ o ∈ s.present, o ≠ i → Item s.frame (s.label o)) :
    Protocol.Pending s p i := by
  refine ⟨p.ticket_literal go,fun o mem other => (menu o mem other).idle.2,?_⟩
  intro o visible
  by_cases same : o = i
  · subst o
    intro b σ _ t read
    rw [go,p.ticket_at]
    exact ticket_inert p b t read
  · exact (menu o visible same).idle.1

variable [DecidableEq O]

/-- Every possible first step, whatever the order of the rows, starts
the requested transform. The wrong twin stays available as data.
There is an actual first step whenever an output identity is free. -/
theorem select_first (valid : action.Solvable s.knowledge)
    (go : s.label i = p.ticket s.frame) (left : s.label j = p.held s.frame)
    (right : s.label o = q.held s.frame) (different : p.op ≠ q.op)
    (ready : Protocol.Ready s i j l) (other : o ≠ i) (available : o ∈ s.present)
    (menu : ∀ h ∈ s.present, h ≠ i → Item s.frame (s.label h)) :
    (∃ w, controller.Select s i j l w ∧ controller.Move s w ∧ l ∈ w.present ∧ p.op.Known w l) ∧
    (∀ k w, ¬ controller.Select s i o k w) ∧
    ∀ w, controller.Move s w →
      (∃ k, Protocol.Released w p k) ∧ o ∈ w.present ∧ controller.Carries w o q.held ∧
      ∀ u, controller.Move w u ↔ p.op.Fires (declarations sig) w u := by
  have request := p.ticket_literal go
  have held := q.held_literal right
  exact ⟨Protocol.release ready valid request (p.held_literal left),
    fun _ _ => Protocol.wrong_twin request held different,
    fun _ => Protocol.ordered (prepared go menu) (separate p) different held available other⟩

#print axioms select_first


/-- A one-shot transform that requests the second transform only on
taking a specified token. The name in the output is still quoted. -/
def grant (x : String) (next : Offer) : ScopedRule :=
  ⟨frame [],⟨[(token x).label (frame [])],[],[],[],[next.ticket (frame [])]⟩,[]⟩

def issue (x : String) (next : Offer) (code : Term sig [] ())
    (normal : Canonical code) (read : decode code = some (.await,grant x next)) : Offer :=
  offer code .await (grant x next) normal read

variable {x : String} {code : Term sig [] ()} {normal : Canonical code}
    {read : decode code = some (.await,grant x q)}

/-- The selected transform has a genuine admitted firing. This proof
also works after the selector added equations to the space. -/
theorem grants (consistent : action.Solvable s.knowledge)
    (ready : Protocol.Ready s i j l)
    (active : (issue x q code normal read).op.Known s i)
    (owns : (token x).Sole s j) :
    let p := issue x q code normal read
    ∃ d : p.op.Choice O (declarations sig) s.frame,
      d.own = i ∧ d.selection = ⟨[j],[],[l]⟩ ∧
        d.firing.Admits action s := by
  intro p
  let d : p.op.Choice O (declarations sig) s.frame :=
    ⟨i,frame [],RuleSyntax.Contextual.canonicalOpening sig s.frame (frame []),⟨[j],[],[l]⟩,[]⟩
  refine ⟨d,rfl,rfl,⟨controller.canonical_fresh s p.op.stored (RuleSyntax.Program.singletonOccurrence _)
    d.withOwn [],?_,List.nodup_singleton _,rfl,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · change ([i,j] : List O).Nodup
    simpa using ready.apart
  · apply (Pair.enabled_iff _ _).mpr
    change (∀ z ∈ [i,j], z ∈ s.present) ∧ (∀ z ∈ ([] : List O), z ∈ s.present) ∧
      (∀ z ∈ [i,j], z ∉ ([] : List O)) ∧ ∀ z ∈ [l], z ∉ s.present
    simp [ready.request,ready.suspended,ready.fresh]
  · obtain ⟨b,g,solved⟩ := consistent
    let h : Assignment (frame []).arity b.arity := fun u => nomatch u
    let joint := RuleSyntax.Contextual.copair sig g h
    let left := RuleSyntax.Contextual.weakenNames sig s.frame (frame [])
    let right := RuleSyntax.Contextual.canonicalOpening sig s.frame (frame [])
    let info : EquationStore (Terms sig (RuleSyntax.Contextual.extend sig s.frame (frame []))) :=
      action.applyStore left s.knowledge ++
        [(action.act right (p.op.atom (frame [])), action.act left (s.label i)),
         (action.act right ((token x).label (frame [])), action.act left (s.label j))] ++ [] ++ []
    refine ⟨b,joint,?_⟩
    change action.Models joint info
    unfold info
    rw [List.append_nil,List.append_nil]
    intro e mem
    rcases List.mem_append.mp mem with prior | more
    · obtain ⟨⟨u,v⟩,old,rfl⟩ := List.mem_map.mp prior
      change action.E (instantiateObservation joint (instantiateObservation left u))
        (instantiateObservation joint (instantiateObservation left v))
      erw [RuleSyntax.Contextual.copair_weaken,RuleSyntax.Contextual.copair_weaken]
      exact solved (u,v) old
    · rcases List.mem_cons.mp more with rfl | last
      · change action.E (instantiateObservation joint (instantiateObservation right (p.op.atom _)))
          (instantiateObservation joint (instantiateObservation left (s.label i)))
        erw [RuleSyntax.Contextual.copair_opening,RuleSyntax.Contextual.copair_weaken]
        change action.E (controller.action.act h (p.op.atom _)) _
        rw [p.op.closed]
        exact active b g solved
      · obtain rfl := List.mem_singleton.mp last
        change action.E (instantiateObservation joint (instantiateObservation right ((token x).label _)))
          (instantiateObservation joint (instantiateObservation left (s.label j)))
        erw [RuleSyntax.Contextual.copair_opening,RuleSyntax.Contextual.copair_weaken]
        exact owns.holds b g solved
  · intro _ _ _
    exact ⟨(fun _ h => nomatch h),(fun _ h => nomatch h)⟩

/-- On every space carrying the selected issuer, its sole resource and
the waiting twin, the issuer can fire and hand on the turn. The second
transform becomes active and cannot win that resource. -/
theorem hand_on [Infinite O] (plain : Legacy.reserved x = false)
    (valid : action.Solvable s.knowledge)
    (live : Protocol.Released s (issue x q code normal read) i)
    (owns : (token x).Sole s j) (apart : i ≠ j)
    (needs : (token x).label q.op.rule.locals ∈ q.op.rule.body.take)
    (held : controller.Carries s o q.held) (visible : o ∈ s.present)
    (other : o ≠ i) (notToken : o ≠ j) :
    ∃ middle last k, controller.Move s middle ∧ controller.Move middle last ∧
      k ∈ last.present ∧ q.op.Known last k ∧ ∀ v, ¬ q.op.Fires (declarations sig) last v := by
  obtain ⟨l,fresh⟩ := Infinite.exists_notMem_finset s.present
  obtain ⟨d,own,sel,ad⟩ := grants valid ⟨live.present,owns.present,apart,fresh⟩ live.active owns
  let p := issue x q code normal read
  have first : (token x).label p.op.rule.locals ∈ p.op.rule.body.take := List.mem_cons_self
  have no : (token x).NoReplacement p.op.rule := by
    intro y member b σ
    change y ∈ [q.ticket (frame [])] at member
    obtain rfl := List.mem_singleton.mp member
    change ¬ controller.action.E ((token x).label b) (controller.action.act σ (q.ticket (frame [])))
    erw [q.ticket_at]
    exact fun eq => token_quiet x b (q.name b) ((action.equivalence _).symm eq)
  have emits : (l,q.ticket p.op.rule.locals) ∈ d.selection.made.zip p.op.rule.body.produce := by
    rw [sel]
    exact List.mem_cons_self
  have spared : o ∉ d.firing.selection.taken := by
    change o ∉ d.own :: d.selection.taken
    simp [own,sel,other,notToken]
  have sep : ∀ b, ¬ action.E ((token x).label b) (q.op.atom b) :=
    fun b eq => token_inert x plain b q.op q.read ((action.equivalence _).symm eq)
  obtain ⟨step,_,⟨k,last,select,release,here,known⟩,lost⟩ :=
    Protocol.ordered_competition (token x) owns first needs sep d (own.symm ▸ live.active)
      ad no emits held visible spared
  exact ⟨_,last,k,step,release,here,known,lost k last select⟩

#print axioms hand_on


private theorem held_ne_token (p : Offer) (a : Frame sig) (x : String) :
    ¬ action.E ((token x).label a) (p.held a) := by
  intro same
  have eq : (([] : Ctx sig), Form.sym x) =
      image (instantiateObservation (point a) (p.held a)) := same (point a)
  rw [held_at] at eq
  have outer' := congrArg outer (Prod.mk.inj eq).2
  rw [outer_quote,(active_at p).1] at outer'
  contradiction

/-- All three firings exist for any four distinct occurrence names.
After the sole ticket chooses the first transform, the first transform
takes the resource and issues the next ticket, and the second transform
is released with its input already spent. No scheduler is assumed. -/
theorem three_steps [Infinite O] {z : O} (plain : Legacy.reserved x = false)
    (needs : (token x).label q.op.rule.locals ∈ q.op.rule.body.take)
    (valid : action.Solvable s.knowledge)
    (ids : [i,j,o,z].Nodup) (space : s.present = {i,j,o,z})
    (go : s.label i = (issue x q code normal read).ticket s.frame)
    (left : s.label j = (issue x q code normal read).held s.frame)
    (right : s.label o = q.held s.frame) (resource : s.label z = (token x).label s.frame) :
    ∃ a b c k, controller.Move s a ∧ controller.Move a b ∧ controller.Move b c ∧
      k ∈ c.present ∧ q.op.Known c k ∧ ∀ v, ¬ q.op.Fires (declarations sig) c v := by
  let p := issue x q code normal read
  simp at ids
  obtain ⟨⟨ij,io,iz⟩,⟨jo,jz⟩,oz⟩ := ids
  obtain ⟨l,fresh⟩ := Infinite.exists_notMem_finset s.present
  have zHere : z ∈ s.present := by simp [space]
  have oHere : o ∈ s.present := by simp [space]
  have lz : l ≠ z := fun eq => fresh (eq.symm ▸ zHere)
  have lo : l ≠ o := fun eq => fresh (eq.symm ▸ oHere)
  have menu : ∀ h ∈ s.present, h ≠ i → Item s.frame (s.label h) := by
    intro h visible other
    simp [space,other] at visible
    rcases visible with rfl | rfl | rfl
    · rw [left]
      exact .held p
    · rw [right]
      exact .held q
    · rw [resource]
      exact .data _ plain
  have before := prepared go menu
  have ready : Protocol.Ready s i j l := ⟨by simp [space],by simp [space],ij,fresh⟩
  obtain ⟨a,step,first,_,active⟩ :=
    Protocol.release ready valid before.command (p.held_literal left)
  have live := before.released (separate p) step
  have held : controller.Carries a o q.held := step.kept lo.symm
    (test := fun b y => action.E (q.held b) y) (q.held_literal right)
  have still : o ∈ a.present := by simp [step.present,Ne.symm jo,Ne.symm io,oHere]
  have sole : (token x).Sole a z := by
    refine ⟨by simp [step.present,Ne.symm iz,Ne.symm jz,zHere],?_,?_⟩
    · apply step.kept lz.symm (test := fun b y => action.E ((token x).label b) y)
      intro b σ _
      erw [resource,(token x).closed]
      exact (action.equivalence _).refl _
    · intro h mem away b σ solved eq
      rw [step.present] at mem
      rcases Finset.mem_insert.mp mem with rfl | old
      · exact token_inert x plain b p.op p.read
          ((action.equivalence _).trans (active b σ solved) ((action.equivalence _).symm eq))
      · obtain ⟨nj,ni,inside⟩ : h ≠ j ∧ h ≠ i ∧ h ∈ s.present := by
          simpa only [Finset.mem_erase] using old
        have atOther : h = o := by simpa [space,nj,ni,away] using inside
        subst h
        exact held_ne_token q b x
          ((action.equivalence _).trans eq ((action.equivalence _).symm (held b σ solved)))
  obtain ⟨b,c,k,take,deliver,existsAt,known,blocked⟩ :=
    hand_on plain step.consistent live sole lz needs held still lo.symm oz
  exact ⟨a,b,c,k,first,take,deliver,existsAt,known,blocked⟩

namespace Contest

/-- Both inputs name the same token. A successful first action requests
the still-suspended second action. -/
def take := Form.list [.sym "take",.sym "x"]
def secondText := Form.list [.sym "await", take]
def firstText := Form.list [.sym "await", take,
  .list [.sym "make",.list [.sym "go",.quote secondText]]]

def secondTree : Term sig [] () := (closed secondText).get (by kernel_reflexivity)
def firstTree : Term sig [] () := (closed firstText).get (by kernel_reflexivity)

def secondRule : ScopedRule := ⟨frame [],⟨[(token "x").label (frame [])],[],[],[],[]⟩,[]⟩

theorem second_normal : Canonical secondTree := by unfold Canonical; kernel_reflexivity
theorem second_decodes : decode secondTree = some (.await,secondRule) := by kernel_reflexivity

def second := offer secondTree .await secondRule second_normal second_decodes

theorem first_normal : Canonical firstTree := by unfold Canonical; kernel_reflexivity
theorem first_decodes : decode firstTree = some (.await,grant "x" second) := by kernel_reflexivity

def first := issue "x" second firstTree first_normal first_decodes

theorem different : first.op ≠ second.op := by
  intro same
  have count := congrArg (fun t : Transform action => t.rule.body.produce.length) same
  exact Nat.one_ne_zero count

def start : RuleSyntax.State (Terms sig) Nat :=
  ⟨frame [],[],{0,1,2,3},fun
    | 0 => first.ticket (frame [])
    | 1 => first.held (frame [])
    | 2 => second.held (frame [])
    | _ => (token "x").label (frame [])⟩

theorem wrong (k : Nat) (w : RuleSyntax.State (Terms sig) Nat) :
    ¬ controller.Select start 0 2 k w :=
  Protocol.wrong_twin (first.ticket_literal rfl) (second.held_literal rfl) different

theorem wins :
    ∃ a b c k, controller.Move start a ∧ controller.Move a b ∧ controller.Move b c ∧
      k ∈ c.present ∧ second.op.Known c k ∧ ∀ v, ¬ second.op.Fires (declarations sig) c v :=
  three_steps (x := "x") (code := firstTree) (normal := first_normal) (read := first_decodes)
    (i := 0) (j := 1) (o := 2) (z := 3) (by decide) List.mem_cons_self
    ⟨_,point _,Interface.Frames.models_nil _⟩ (by decide) rfl rfl rfl rfl rfl

end Contest

#print axioms three_steps
#print axioms Contest.wins
#print axioms Contest.wrong

end Mettapedia.GSLT.Compilation.ProgramText.Scoped.Scheduling
