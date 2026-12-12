module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiring

/-! # Publishing a decision with several pinned declaration reads
One firing reads the named physical slots, takes one addressed control
slot, and puts its new value back there. The read list need not be
nonempty. A client's proof that this is a complete snapshot is separate:
positive reads alone cannot establish that an unlisted equation is absent. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CataloguePublication
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleDomains RulePositions Publication
open RuleDomains.ClosedValues (ground)
variable {O : Type} [DecidableEq O]
abbrev Read (O : Type) := Address O × Tree

def clause (decl : List Tree) (old next : Tree) : Clause Unit :=
  {core := ⟨(),⟨[old],decl,[],[],[next]⟩,[]⟩, outputs := [.atTake 0]}
def code (decl : List Tree) (old next : Tree) : Rules Unit := {clauses := {clause decl old next}}
abbrev E := Extensions.identity.{0,0,0,0} ground
def issue (rs : List (Read O)) (dst : Address O) (old next : Tree) :
    Firing (Slot O) E (rulesOf (code (rs.map Prod.snd) old next)) () :=
  ⟨(clause (rs.map Prod.snd) old next).core,⟨⟨(clause (rs.map Prod.snd) old next,[]),rfl⟩,rfl⟩,PUnit.unit,(),
    ⟨[.site dst],rs.map (fun x => .site x.1),[.output dst]⟩,[]⟩

def prepared (rs : List (Read O)) (dst : Address O) (old next : Tree) :
    Interchange.Prepared ground (code (rs.map Prod.snd) old next) O () where
  event := issue rs dst old next
  clause := clause (rs.map Prod.snd) old next
  captures := []
  edits := [.put dst next]
  member := rfl
  specialized := rfl
  literals := by simp
  placement := by simp [issue,clause,placed]
  plan := by simp [issue,clause,Firing.opened,RuleInstance.map,ground,writes?,takeWrite,makeWrite]

def Pinned (m : Policy) (s : Store O) (rs : List (Read O)) (dst : Address O) :=
  ∀ x ∈ rs, x.1 ≠ dst ∧ x.1.1 ∈ s.live ∧ probe m (s.label x.1.1) x.1.2 = some x.2

/-- Every read in the issued event is witnessed at its exact address,
including repeated labels. The sole write is not one of those reads. -/
theorem ready (m : Policy) (k : EquationStore Tree) (s : Store O) (rs : List (Read O))
    (dst : Address O) (old next : Tree) (consistent : ground.Models (a := ()) (b := ()) () k)
    (pins : Pinned m s rs dst) (live : dst.1 ∈ s.live) (focus : probe m (s.label dst.1) dst.2 = some old) :
    Interchange.Ready ground m k s (prepared rs dst old next) := by
  let state := Interchange.state () k s
  let view := expose m state
  let f := issue rs dst old next
  have takeMem : Slot.site dst ∈ view.present := (site_iff m state ..).mpr ⟨live,by simp [state,Interchange.state,focus]⟩
  have notOut : Slot.output dst ∉ view.present := output_not_present m state dst
  have rdMem (x) (hx : x ∈ rs) : Slot.site x.1 ∈ view.present :=
    (site_iff m state ..).mpr ⟨(pins _ hx).2.1,by simp [state,Interchange.state,(pins _ hx).2.2]⟩
  have value (x) (hx : x ∈ rs) : view.label (.site x.1) = x.2 := by
    change (probe m (s.label x.1.1) x.1.2).getD _ = x.2; simp [(pins _ hx).2.2]
  have own : view.label (.site dst) = old := by change (probe m (s.label dst.1) dst.2).getD _ = _; simp [focus]
  have valid : RootCommit.validate view.present f.selection = true := by
    simp [RootCommit.validate,f,issue,takeMem,notOut,List.all_map,Function.comp_def]
    intro a b t h; exact ⟨rdMem _ h,(pins _ h).1⟩
  have zipped (xs : List (Read O)) (part : ∀ x ∈ xs, x ∈ rs) :
      (xs.map Prod.snd).zipWith (fun t o => (t,view.label o)) (xs.map (fun x => Slot.site x.1)) =
      xs.map (fun x => (x.2,x.2)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [value x (part _ List.mem_cons_self),ih (fun a h => part _ (List.mem_cons_of_mem _ h))]
  have info : f.information ground view = k ++ [(old,old)] ++ rs.map (fun x => (x.2,x.2)) := by
    change k.map (fun x => (x.1,x.2)) ++ [(old,view.label (.site dst))] ++
      ((rs.map Prod.snd).map id).zipWith (fun t o => (t,view.label o)) (rs.map (fun x => Slot.site x.1)) ++ [] = _
    simp [zipped rs (fun _ h => h),own]
  refine ⟨⟨by simp [prepared,clause],.nil⟩,?_⟩
  apply (admits_iff (X := ground) (s := view) f).mpr
  refine ⟨fun _ _ _ => ⟨(),fun _ _ => rfl,fun _ _ => rfl⟩,?_,(RootCommit.validate_iff ..).mp valid,?_,?_,?_⟩
  · simp [f,issue,clause]
  · rw [info,List.append_assoc]
    refine ⟨(),(),(Interface.Frames.models_append (X := ground) () _ _).mpr ⟨consistent,?_⟩⟩
    intro eq mem
    simp only [List.singleton_append,List.mem_cons,List.mem_map] at mem
    rcases mem with rfl | ⟨x,_,rfl⟩ <;> rfl
  · intro test member; cases member
  · intro test member; cases member

theorem publish (m : Policy) (k : EquationStore Tree) (s : Store O) (rs : List (Read O))
    (dst : Address O) (old next updated : Tree) (consistent : ground.Models (a := ()) (b := ()) () k)
    (pins : Pinned m s rs dst) (live : dst.1 ∈ s.live) (focus : probe m (s.label dst.1) dst.2 = some old)
    (edit : Edit (s.label dst.1) dst.2 next updated) (can : Write O → Bool) (allow : can (.put dst next) = true) :
    ∃ k', Fires (E := E) (.parts m (code (rs.map Prod.snd) old next)) ground (Interchange.state () k s)
      (Interchange.state () k' {s with label := Function.update s.label dst.1 updated}) can := by
  exact ⟨_,Interchange.fires_of_ready ground m k s _ (prepared rs dst old next) can
    (ready m k s rs dst old next consistent pins live focus) (.cons allow (.put live edit) .nil)⟩

/-- Invert a physical firing even when write authority permits more than
one site. The chosen site, checked authority, edit and resulting store
are recovered from the firing rather than supplied as a reference edit. -/
theorem invert {m : Policy} {k k' : EquationStore Tree} {s out : Store O} {decl : List Tree}
    {old next : Tree} {can : Write O → Bool}
    (step : Fires (E := E) (.parts m (code decl old next)) ground (Interchange.state () k s)
      (Interchange.state () k' out) can) :
    ∃ (site : Address O) (updated : Tree), site.1 ∈ s.live ∧ can (.put site next) = true ∧
      Edit (s.label site.1) site.2 next updated ∧ out = {s with label := Function.update s.label site.1 updated} := by
  obtain ⟨f,c,_,es,target,member,specialized,_,_,placed_,adm,_,plan,staged,end_⟩ := step
  obtain rfl : c = clause decl old next := member
  have rule : f.rule = (clause decl old next).core := specialized
  obtain ⟨_,_,nt,_,nm,_⟩ := ((admits_iff (X := ground) (s := expose m (Interchange.state () k s)) f).mp adm).2.1
  rw [rule] at nt nm
  obtain ⟨take,takes⟩ := List.length_eq_one_iff.mp nt.symm
  obtain ⟨make,makes⟩ := List.length_eq_one_iff.mp nm.symm
  have produces : (f.opened ground).produce = [next] := by
    change f.rule.body.produce.map id = _; rw [rule]; rfl
  change placed f.selection.taken [.atTake 0] f.selection.made = true at placed_
  rw [takes,makes] at placed_
  cases make with
  | site site => rcases site with ⟨i,p⟩; cases p <;> cases placed_
  | output site =>
    have at_ : take = .site site := by simpa [placed] using placed_
    rw [produces] at plan
    unfold writes? at plan
    rw [takes,makes,at_] at plan
    have edits : es = [.put site next] := by simpa [takeWrite,makeWrite,bind,Option.bind,pure] using plan.symm
    rw [edits] at staged
    change stage can s [.put site next] = some target at staged
    cases (batch_exact ..).mp staged with
    | cons allow first tail =>
      cases tail
      cases first with
      | put live edit =>
        have store := congrArg (fun t : State ClosedValues.T O => Store.mk t.present t.label) end_
        exact ⟨_,_,live,allow,edit,store⟩

/-- Authority for this position only. The new value does not decide the authority. -/
def writeAt (dst : Address O) : Write O → Bool
  | .put site _ => decide (site = dst)
  | _ => false

/-- In the single-declaration specialization, every authorized result is
the same path-copy update. No compiler representation or evaluator enters
this inversion. -/
theorem literal_output (read redex result updated : Tree) (dst : Address O) (st : Store O) {out : Store O}
    {policy : RulePositions.Policy} (k k' : EquationStore Tree)
    (physical : Fires (E := E) (.parts policy (ScopedTransferFiring.code read redex result)) ground
      (Interchange.state () k st) (Interchange.state () k' out) (writeAt dst))
    (current : Edit (st.label dst.1) dst.2 result updated) :
    out = {st with label := Function.update st.label dst.1 updated} := by
  obtain ⟨site,t,_,auth,edit,store⟩ := invert (decl := [read]) (old := redex) (next := result) physical
  obtain rfl : site = dst := of_decide_eq_true auth
  have same := Option.some.inj (((replace_exact ..).mpr edit).symm.trans ((replace_exact ..).mpr current))
  simpa only [same] using store

def onlyAt (dst : Address O) (can : Write O → Bool) : Write O → Bool
  | .put loc val => decide (loc=dst) && can (.put loc val)
  | _ => false

/-- Exact storage meaning of the selected application word. It is the
client's job to establish its matching, coverage and contraction law.
The store checks the permitted addresses and the writer's actual right. -/
theorem replay_iff (m : Policy) (k : EquationStore Tree) (s out : Store O) (rs : List (Read O))
    (dst : Address O) (old next : Tree) (can : Write O → Bool)
    (consistent : ground.Models (a := ()) (b := ()) () k) (pins : Pinned m s rs dst)
    (live : dst.1 ∈ s.live) (focus : probe m (s.label dst.1) dst.2 = some old) :
    (∃ k', Fires (E := E) (.parts m (code (rs.map Prod.snd) old next)) ground
      (Interchange.state () k s) (Interchange.state () k' out) (onlyAt dst can)) ↔
      can (.put dst next) = true ∧ ∃ updated,
        replace? (s.label dst.1) dst.2 next = some updated ∧
        out = {s with label := Function.update s.label dst.1 updated} := by
  constructor
  · rintro ⟨_,physical⟩
    obtain ⟨site,updated,_,allowed,edit,rfl⟩ := invert physical
    obtain ⟨rfl,right⟩ : site=dst ∧ can (.put site next)=true := by simpa [onlyAt] using allowed
    exact ⟨right,updated,(replace_exact ..).mpr edit,rfl⟩
  · rintro ⟨allow,updated,edit,rfl⟩
    exact publish m k s rs dst old next updated consistent pins live focus
      ((replace_exact ..).mp edit) (onlyAt dst can) (by simp [onlyAt,allow])

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CataloguePublication
