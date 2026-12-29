module

import all Init.Prelude
public import Mettapedia.Languages.MeTTa.Relay.DependentInterface
public import Mettapedia.Languages.MeTTa.Relay.InterfaceProjection

/-!
# Replaying an interpreted telescope in a different order

A proof has local positions; its module has names. A receiving library
may put the same names at other positions, add unrelated entries and
supply new implementations of the parameters. The map on positions
and the substitution on values must commute on every selected slot.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.InterfaceRelocation

open SignatureFormation TransparentComparison DependentInterface
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization

variable {Q : Rules Tower.Head} {s t v : Frame} {p : Reading s} {r : Reading t}
    {out : Reading v} {e : Entry}

/-- A change of frame for names and a typed substitution for
their interpretations. No order preservation is required. -/
structure Link (Q : Rules Tower.Head) {s t : Frame} (p : Reading s) (r : Reading t) where
  pos : Ren s.size t.size
  domains : CtxRen s.context t.context pos
  names : Keeps s.names t.names pos
  values : Sub Tower.Head p.size r.size
  typed : SubstMor Q p.target r.target values
  agrees : ∀ i, subst values (p.assign i) = r.assign (pos i)

namespace Link

def identity (Q : Rules Tower.Head) (p : Reading s) : Link Q p p where
  pos := idRen
  domains := CtxRen.id _
  names := fun x a h => by rwa [rename_id]
  values := ids
  typed := .identity _
  agrees i := subst_ids _

def thenLink (a : Link Q p r) (b : Link Q r out) : Link Q p out where
  pos i := b.pos (a.pos i)
  domains := CtxRen.comp a.domains b.domains
  names x z h := by
    have := b.names x _ (a.names x z h)
    rwa [rename_comp] at this
  values := subComp b.values a.values
  typed := b.typed.compose a.typed
  agrees i := by rw [← subst_subComp, a.agrees, b.agrees]

theorem reads (h : Link Q p r) {x : ATm Nat 0} {z : ATm Tower.Head s.size}
    (seen : readSource s x = some z) : readSource t x = some (ATm.rename h.pos z) := by
  have move := InterfaceProjection.annotated_rename h.names Fin.elim0 x seen
  have none : (fun i : Fin 0 => h.pos (Fin.elim0 i)) = Fin.elim0 :=
    funext fun i => i.elim0
  rwa [none] at move

theorem term (h : Link Q p r) (x : Tm Tower.Head s.size) :
    subst h.values (subst p.assign x) = subst r.assign (rename h.pos x) := by
  rw [subst_comp, subst_rename]
  exact congrArg (fun env => subst env x) (funext h.agrees)

theorem written (h : Link Q p r) (x : ATm Tower.Head s.size) :
    ATm.through h.values (ATm.through p.assign x) =
      ATm.through r.assign (ATm.rename h.pos x) := by
  rw [ATm.through_comp]
  unfold ATm.through
  rw [ATm.subst_rename]
  exact congrArg (fun env => ATm.subst env x) (funext fun i =>
    congrArg ATm.ofTm (h.agrees i))

theorem client (h : Link Q p r) {claim : Claim}
    (ok : Checked Q p claim) : Checked Q r claim := by
  obtain ⟨A,x,dom,body,⟨u,level,formed⟩,ok⟩ := ok
  refine ⟨_,_,h.reads dom,h.reads body,⟨u,level,?_⟩,?_⟩
  · simpa only [h.written, subst] using formed.through h.typed
  · unfold At at ok ⊢
    simpa only [h.written, h.term, ATm.erase_rename] using ok.through h.typed

theorem comparison (h : Link Q p r) {c : Comparison} (ok : Agrees Q s p c) :
    Agrees Q t r c := by
  obtain ⟨hl,hr,x,y,A,l,k,u,proved⟩ := ok
  have more : Extension s t := ⟨h.pos,h.domains,h.names⟩
  refine ⟨InterfaceProjection.keep_client more hl,InterfaceProjection.keep_client more hr,
    _,_,_,read_rename h.names _ l,read_rename h.names _ k,read_rename h.names _ u,?_⟩
  simpa only [h.term] using proved.substitute h.typed

end Link

/-- The receiving library supplies the name at the requested type.
If a body was exposed it also supplies the specified computation. -/
def Supplies (Q : Rules Tower.Head) (r : Reading t) (e : Entry) :=
  ∃ (i : Fin t.size) (A : ATm Tower.Head t.size),
    resolve t.names e.name = some (.var i) ∧ readSource t e.type = some A ∧
    t.context.lookup i = A.erase ∧
    Typed Q r.target (r.assign i) (subst r.assign A.erase) ∧
    ∀ x, e.body = some x → ∃ z, readSource t x = some z ∧
      subst r.assign z.erase = r.assign i

theorem Supplies.keep (h : Link Q p r) (offered : Supplies Q p e) : Supplies Q r e := by
  obtain ⟨i,A,atName,domain,actual,typed,implementation⟩ := offered
  refine ⟨h.pos i, _, h.names _ _ atName, h.reads domain, ?_, ?_, ?_⟩
  · rw [h.domains, actual, ATm.erase_rename]
  · rw [ATm.erase_rename, ← h.term, ← h.agrees]
    exact typed.substitute h.typed
  · intro x asked
    obtain ⟨z,readZ,eq⟩ := implementation x asked
    refine ⟨_,h.reads readZ,?_⟩
    rw [ATm.erase_rename, ← h.term, eq, h.agrees]

theorem added {b : Binding} (fresh : resolve s.names b.name = none)
    (A z : Tm Tower.Head s.size) : Nonempty (Link Q p (p.add b A z)) := by
  obtain ⟨name, T, val, opacity⟩ := b
  cases opacity
  · exact ⟨⟨wk, CtxRen.wk _ _, Keeps.extend fresh, ids, .identity _, fun _ => subst_ids _⟩⟩
  refine ⟨⟨wk, CtxRen.wk _ _, Keeps.extend fresh, renSub wk, ?_, ?_⟩⟩
  · intro j
    change Typed Q (.snoc p.target (subst p.assign A)) (.var (Fin.succ j))
      (subst (renSub wk) (p.target.lookup j))
    rw [subst_renSub]
    exact .var (Fin.succ j)
  · intro i
    exact subst_renSub wk _

private theorem newestName {name : DeclName} (fresh : resolve s.names name = none)
    (A : Tm Tower.Head s.size) : resolve (s.add name A).names name = some (.var (0 : Fin (s.size+1))) := by
  have free : builtin name = none := by
    unfold resolve at fresh
    split at fresh <;> first | assumption | contradiction
  exact newest _ _ free

private theorem next_read {x : DeclName} {a : ATm Nat 0} {y : ATm Tower.Head s.size}
    (fresh : resolve s.names x = none) (A : Tm Tower.Head s.size)
    (seen : readSource s a = some y) :
    readSource (s.add x A) a = some (ATm.rename wk y) := by
  have move := InterfaceProjection.annotated_rename (Keeps.extend fresh) Fin.elim0 a seen
  have none : (fun i : Fin 0 => wk (Fin.elim0 i : Fin s.size)) = Fin.elim0 :=
    funext fun i => i.elim0
  rwa [none] at move

theorem supplies_here (use : DeclName → Bool) {b : Binding}
    {A z : ATm Tower.Head s.size} (fresh : resolve s.names b.name = none)
    (dom : readSource s b.type = some A) (body : readSource s b.value = some z)
    (value : At Q p z A) : Supplies Q (p.add b A.erase z.erase) (present use b) := by
  obtain ⟨key,T,y,opacity⟩ := b
  refine ⟨(0 : Fin (s.size+1)),_,newestName fresh A.erase, next_read fresh A.erase dom, ?_, ?_, ?_⟩
  · change rename wk A.erase = (ATm.rename wk A).erase
    rw [ATm.erase_rename]
  · have typed := value.erase
    rw [ATm.erase_through] at typed
    cases opacity
    · change Typed Q p.target (subst p.assign z.erase)
        (subst (consSub (subst p.assign z.erase) p.assign) (ATm.rename wk A).erase)
      rwa [ATm.erase_rename, subst_consSub_rename_wk]
    · change Typed Q (.snoc p.target (subst p.assign A.erase)) (.var 0)
        (subst (liftSub p.assign) (ATm.rename wk A).erase)
      rw [ATm.erase_rename, subst_liftSub_wk]
      exact .var _
  · intro x requested
    cases opacity <;> simp [present, PartialTransparency.restrict] at requested
    obtain ⟨_,rfl⟩ := requested
    refine ⟨_,next_read fresh A.erase body,?_⟩
    change subst (consSub (subst p.assign z.erase) p.assign) (ATm.rename wk z).erase =
      subst p.assign z.erase
    rw [ATm.erase_rename, subst_consSub_rename_wk]

/-- Later opaque declarations shift values, whereas later transparent
ones do not. In both cases each earlier offer remains accessible. -/
theorem supplied {bs : List Binding} (use : DeclName → Bool)
    (block : Admits Q s p bs t r) :
    Nonempty (Link Q p r) ∧ ∀ e ∈ bs.map (present use), Supplies Q r e := by
  induction block with
  | nil => exact ⟨⟨Link.identity Q _⟩, by simp⟩
  | @cons s r b bs A z v out fresh dom read _ body _ ih =>
    obtain ⟨⟨last⟩, rest⟩ := ih
    obtain ⟨first⟩ := added (Q := Q) (p := r) fresh A.erase z.erase
    refine ⟨⟨first.thenLink last⟩, ?_⟩
    rw [List.map_cons]
    intro e here
    rcases List.mem_cons.mp here with rfl | later
    · exact (supplies_here use fresh dom read body).keep last
    exact rest _ later

private theorem extend_names {ρ : Ren s.size t.size} {key : DeclName}
    (kept : Keeps s.names t.names ρ) (fresh : resolve s.names key = none)
    {i : Fin t.size} (decl : resolve t.names key = some (.var i)) :
    Keeps (push s.names key) t.names (Fin.cases i ρ) := by
  intro x u defined
  by_cases same : x = key
  · subst x
    have free : builtin key = none := by
      unfold resolve at fresh
      split at fresh <;> first | assumption | contradiction
    rw [newest _ _ free] at defined
    cases defined
    exact decl
  rw [older _ same] at defined
  obtain ⟨y,read,rfl⟩ := Option.map_eq_some_iff.mp defined
  rw [rename_comp]
  exact kept x _ read

/-- Consume an entry at any matching position in the receiving
frame. The declared domain is interpreted in the old prefix. -/
theorem enter_link (h : Link Q p r) (offered : Supplies Q r e)
    (seen : enter s p e = some ⟨v,out⟩) : Nonempty (Link Q out r) := by
  obtain ⟨i,T,decl,domain,actual,typed,implementation⟩ := offered
  rw [enter] at seen
  obtain ⟨_, fresh, next⟩ := Option.bind_eq_some_iff.mp seen
  have unused : resolve s.names e.name = none := by
    cases hres : resolve s.names e.name <;> simp_all
  obtain ⟨A,read,done⟩ := Option.bind_eq_some_iff.mp next
  obtain rfl := Option.some.inj (domain.symm.trans (h.reads read))
  let θ : Ren (s.size+1) t.size := Fin.cases i h.pos
  have names : Keeps (push s.names e.name) t.names θ :=
    extend_names h.names unused decl
  have domains : CtxRen (s.add e.name A.erase).context t.context θ := by
    have reduce (u : Tm Tower.Head s.size) : rename θ (rename wk u) = rename h.pos u := by
      rw [rename_comp]; rfl
    intro j
    refine Fin.cases ?_ (fun u => ?_) j
    · change t.context.lookup i = rename θ (rename wk A.erase)
      rw [actual, ATm.erase_rename, reduce]
    · change t.context.lookup (h.pos u) = rename θ (rename wk (s.context.lookup u))
      rw [h.domains, reduce]
  cases hb : e.body with
  | none =>
    rw [hb] at done
    cases done
    rw [ATm.erase_rename, ← h.term] at typed
    refine ⟨⟨θ, domains, names, consSub (r.assign i) h.values, h.typed.cons _ typed, ?_⟩⟩
    change ∀ j : Fin (s.size+1), subst (consSub (r.assign i) h.values)
      (liftSub p.assign j) = r.assign (θ j)
    intro j
    refine Fin.cases rfl ?_ j
    intro k
    exact (subst_consSub_rename_wk _ _ _).trans (h.agrees k)
  | some body =>
    rw [hb] at done
    obtain ⟨z, readZ, endAt⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨result, actual, value⟩ := implementation body hb
    obtain rfl := Option.some.inj (actual.symm.trans (h.reads readZ))
    cases endAt
    rw [ATm.erase_rename, ← h.term] at value
    refine ⟨⟨θ,domains,names,h.values,h.typed,?_⟩⟩
    change ∀ j : Fin (s.size+1), subst h.values
      (consSub (subst p.assign z.erase) p.assign j) = r.assign (θ j)
    exact Fin.cases value h.agrees

theorem scan_link {entries : List Entry} (h : Link Q p r)
    (all : ∀ e ∈ entries, Supplies Q r e)
    (seen : scan ⟨s,p⟩ entries = some ⟨v,out⟩) :
    Nonempty (Link Q out r) := by
  induction entries generalizing s with
  | nil => cases seen; exact ⟨h⟩
  | cons e es ih =>
    rw [scan, List.foldlM_cons] at seen
    obtain ⟨⟨mid,view⟩, first, rest⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨link⟩ := enter_link h (all e List.mem_cons_self) first
    exact ih link (fun x hx => all x (List.mem_cons_of_mem _ hx)) rest

/-- Neither a common order nor a common number of declarations
nor unchanged bodies of parameters is required. The selected rows
must be the same written entries, with a successful original scan. -/
theorem move {entries : List Entry} {ds : List Binding} (use : DeclName → Bool)
    (seen : scan ⟨s,p⟩ entries = some ⟨v,out⟩) (block : Admits Q s p ds t r)
    (presentAtTarget : entries ⊆ ds.map (present use)) :
    Nonempty (Link Q out r) := by
  obtain ⟨⟨link⟩, offers⟩ := supplied use block
  exact scan_link link (fun x hx => offers x (presentAtTarget hx)) seen

open NumbersWithIdentity

theorem transfer {entries : List Entry} {ds : List Binding} (use : DeclName → Bool)
    {l : Levels} {fuel k : Nat} {claim : Claim}
    (checked : assess l fuel ⟨s,p⟩ entries claim = true)
    (installed : install l k ⟨s,p⟩ ds = some ⟨t,r⟩)
    (presentAtTarget : entries ⊆ ds.map (present use)) :
    Checked (rules l) r claim := by
  unfold assess at checked
  split at checked <;> try contradiction
  rename_i state seen
  cases state
  obtain ⟨link⟩ := move use seen (install_sound installed) presentAtTarget
  exact link.client (check_sound checked)

namespace Controls

open DependentInterface.Controls

def spare : Binding := ⟨`spare,num,z,true⟩
def edited := [report (.app (.const `succ) z),spare,scalar,proof]

theorem different_order :
    (install levels 96 base edited).isSome = true ∧
    (install levels 96 base [proof,spare,scalar]).isNone = true ∧
    (scan base ([scalar,scalar].map (present use))).isNone = true := by
  decide +kernel

theorem after_edit : ∃ t : Frame, ∃ dest : Reading t,
    Admits (rules levels) base.1 base.2 edited t dest ∧
    Checked (rules levels) dest question := by
  obtain ⟨⟨t,dest⟩,done⟩ := Option.isSome_iff_exists.mp different_order.1
  refine ⟨t,dest,install_sound done,transfer use projection.1 done ?_⟩
  intro e member
  simp only [old,edited,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at *
  rcases member with rfl | rfl | rfl
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))
  exact .inl rfl

end Controls

end Mettapedia.Languages.MeTTa.Relay.InterfaceRelocation
