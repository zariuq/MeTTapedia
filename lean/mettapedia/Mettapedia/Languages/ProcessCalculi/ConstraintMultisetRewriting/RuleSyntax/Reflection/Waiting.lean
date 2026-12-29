module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.HigherOrder
public import Mettapedia.OSLF.Syntax.RhoPayloadResources

/-!
# Communication as one waiting transform per receiver

Use the strict payload presentation of rho. Its input binds a process
variable. At name positions the variable is quoted, and where that
received name is dropped the process variable itself occurs. A separate
literal drop of a quotation is inert in this presentation.

At a receiver on channel `c` with continuation `K`, the residual transform
waits for an output on `c`. Both occurrences are taken together and the
result is the capture-avoiding instance of `K`. The output is a genuine
contextual variable of arity `Γ`, so this works for each ambient context,
including beneath a binder.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting.Waiting

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.OSLF.Binding.RhoPayloadPresentation
open Interface.Frames (Frame contextual)
open Contextual (Terms declarations)
open MeTTaCalculus.OccurrenceCommits (mem_fire)

abbrev Process (Γ : Ctx sig) := Term sig Γ Srt.pr
abbrev Channel (Γ : Ctx sig) := Term sig Γ Srt.nm
abbrev Body (Γ : Ctx sig) := Process (Srt.pr :: Γ)
abbrev ground : Frame sig := ⟨Empty, fun x => nomatch x⟩
abbrev localFrame (Γ : Ctx sig) : Frame sig := ⟨Unit, fun _ => (Γ,Srt.pr)⟩
abbrev action := contextual sig
abbrev ext := declarations sig

variable {Γ : Ctx sig} {a b : Frame sig}

def label (a : Frame sig) (p : Process Γ) : Terms sig a :=
  observe (Rigid.includeTerm a.arity p)

theorem label_injective (a : Frame sig) : Function.Injective (fun p : Process Γ => label a p) :=
  fun x y h => Rigid.include_injective a.arity x y (observe_injective h)

theorem label_at (σ : Assignment a.arity b.arity) (p : Process Γ) :
    instantiateObservation σ (label a p) = label b p :=
  congrArg observe (Rigid.instantiate_include σ p)

def message (a : Frame sig) (c : Channel Γ) (y : Term (signature sig a.arity) Γ Srt.pr) :
    Term (signature sig a.arity) Γ Srt.pr :=
  .op (.inl Op.out) (.cons (Rigid.includeTerm a.arity c) (.cons y .nil))

def payload (Γ : Ctx sig) := generator (localFrame Γ).arity ()

def residual (c : Channel Γ) (K : Body Γ) : Rule (Terms sig) :=
  ⟨localFrame Γ,
    ⟨[observe (message _ c (payload Γ))],[],[],[],
      [observe (inst (Rigid.includeTerm (localFrame Γ).arity K) (payload Γ))]⟩,[]⟩

/-- The input itself is the description. No second registration occurs. -/
def waiting (c : Channel Γ) (K : Body Γ) : Transform action :=
  ⟨.await, residual c K, fun a => label a (inpT c K), fun σ => label_at σ _⟩

theorem input_injective {c c' : Channel Γ} {K K' : Body Γ} (eq : inpT c K = inpT c' K') :
    c = c' ∧ K = K' := by
  have parts := Args.cons.inj (eq_of_heq (Term.op.inj eq).2)
  exact ⟨parts.1,(Args.cons.inj parts.2).1⟩

def language (Γ : Ctx sig) : Language action where
  reads := {t | ∃ (c : Channel Γ) (K : Body Γ), waiting c K = t}
  unique := by
    rintro _ ⟨c,K,rfl⟩ _ ⟨c',K',rfl⟩ a eq
    obtain ⟨rfl,rfl⟩ := input_injective (label_injective a
      (show label a (inpT c K) = label a (inpT c' K') from eq))
    rfl

theorem message_at (c : Channel Γ) (σ : Assignment (localFrame Γ).arity a.arity) :
    instantiateObservation σ (observe (message _ c (payload Γ))) = observe (message a c (σ ())) := by
  apply congrArg observe
  simp only [message, payload, instantiate, instantiateArgs, Rigid.instantiate_include,
    instantiate_generator]

theorem continuation_at (K : Body Γ) (σ : Assignment (localFrame Γ).arity a.arity) :
    instantiateObservation σ
        (observe (inst (Rigid.includeTerm (localFrame Γ).arity K) (payload Γ))) =
      observe (inst (Rigid.includeTerm a.arity K) (σ ())) := by
  apply congrArg observe
  unfold inst
  rw [instantiate_bind, Rigid.instantiate_include]
  congr 1
  funext sort index
  cases index with
  | zero => exact instantiate_generator σ ()
  | succ => rfl

theorem message_inversion {c : Channel Γ} {x : Term (signature sig a.arity) Γ Srt.pr}
    {p : Process Γ} (eq : observe (message a c x) = label a p) :
    ∃ q, p = outT c q ∧ x = Rigid.includeTerm a.arity q := by
  have same := observe_injective eq
  cases p with
  | var => cases same
  | op op args =>
    cases op with
    | nil | par | inp | drp => cases same
    | out =>
      match args with
      | .cons ch (.cons q .nil) =>
        have parts := Args.cons.inj (eq_of_heq (Term.op.inj same).2)
        obtain rfl : c = ch := Rigid.include_injective _ _ _ parts.1
        exact ⟨q,rfl,(Args.cons.inj parts.2).1⟩

/-- A bag with an explicit identity for every occurrence. -/
structure Space (Γ : Ctx sig) (O : Type) where
  present : Finset O
  term : O → Process Γ

variable {O : Type} [DecidableEq O] (s : Space Γ O) (i j k : O)

def Space.store (s : Space Γ O) : State (Terms sig) O :=
  ⟨ground,[],s.present,fun o => label ground (s.term o)⟩

def choose (c : Channel Γ) (K : Body Γ) :=
  HigherOrder.choose (waiting c K) s.store i ⟨[j],[],[k]⟩ []

/-- The three resource conditions on the input, output and fresh result. -/
structure Ready : Prop where
  recv : i ∈ s.present
  send : j ∈ s.present
  different : i ≠ j
  fresh : k ∉ s.present

theorem admits (ready : Ready s i j k) (c : Channel Γ) (q : Process Γ) (K : Body Γ)
    (input : s.term i = inpT c K) (output : s.term j = outT c q) :
    (choose s i j k c K).firing.Admits action s.store := by
  let g : Assignment ground.arity ground.arity := fun x => nomatch x
  let h : Assignment (localFrame Γ).arity ground.arity := fun _ => Rigid.includeTerm ground.arity q
  let joint := Contextual.copair sig (F := ground) (N := localFrame Γ) (B := ground) g h
  refine ⟨⟨HigherOrder.fresh _ _ _ _ _, List.nodup_cons.mpr ⟨?_,List.nodup_singleton _⟩,
    List.nodup_singleton _, rfl,rfl,rfl,rfl⟩, ?_, ⟨ground,joint,?_⟩,?_⟩
  · exact fun m => ready.different (List.mem_singleton.mp m)
  · apply (Pair.enabled_iff _ _).mpr
    change (∀ o ∈ [i,j], o ∈ s.present) ∧ (∀ o ∈ ([] : List O), o ∈ s.present) ∧
      (∀ o ∈ [i,j], o ∉ ([] : List O)) ∧ ∀ o ∈ [k], o ∉ s.present
    simp [ready.recv, ready.send, ready.fresh]
  · intro e mem
    change e ∈ [(_, _),(_, _)] at mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact (Contextual.copair_opening sig g h _).trans ((label_at h _).trans
        ((congrArg (label ground) input.symm).trans
          ((label_at g (s.term i)).symm.trans (Contextual.copair_weaken sig g h _).symm)))
    · obtain rfl := List.mem_singleton.mp m
      exact (Contextual.copair_opening sig g h _).trans ((message_at c h).trans
        ((congrArg (label ground) output.symm).trans
          ((label_at g (s.term j)).symm.trans (Contextual.copair_weaken sig g h _).symm)))
  · intro _ _ _
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩


/-- The output means the same process at every solution of the result. -/
def Carries (w : State (Terms sig) O) (o : O) (p : Process Γ) : Prop :=
  ∀ (b : Frame sig) (σ : Assignment w.frame.arity b.arity), action.Models σ w.knowledge →
    instantiateObservation σ (w.label o) = label b p

variable {s i j k} {c : Channel Γ} {K : Body Γ}

omit [DecidableEq O] in
/-- Inverting the second take recovers an actual output on the same
channel. Every solution gives the same payload. -/
theorem solves (d : (waiting c K).Choice O ext s.store.frame)
    (sel : d.selection = ⟨[j],[],[k]⟩)
    (σ : Assignment (ext.target d.ext).arity b.arity)
    (solved : action.Models σ (d.firing.information action s.store)) :
    ∃ q, s.term j = outT c q ∧ (Assignment.compose σ d.opening) () = Rigid.includeTerm b.arity q := by
  let template := observe (message _ c (payload Γ))
  have inTake : (action.act d.opening template, j) ∈
      (d.firing.opened action).take.zip d.firing.selection.taken := by
    change (_,j) ∈ [_,_].zip (d.own :: d.selection.taken)
    rw [sel]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have matched := d.firing.take_solved (s := s.store) solved inTake
  change instantiateObservation σ (instantiateObservation d.opening template) =
    instantiateObservation σ (instantiateObservation (ext.weaken d.ext) (label ground (s.term j))) at matched
  erw [instantiateObservation_comp, instantiateObservation_comp, label_at] at matched
  exact message_inversion ((message_at c (Assignment.compose σ d.opening)).symm.trans matched)

/-- The made process is the native instance of the continuation. -/
theorem produces {q : Process Γ} (d : (waiting c K).Choice O ext s.store.frame)
    (sel : d.selection = ⟨[j],[],[k]⟩)
    (ad : d.firing.Admits action s.store) (sent : s.term j = outT c q) :
    Carries (d.firing.result action s.store) k (inst K q) := by
  intro b σ solved
  obtain ⟨q',eq,value⟩ := solves (b := b) d sel σ solved
  rw [sent] at eq
  have parts := Args.cons.inj (eq_of_heq (Term.op.inj eq).2)
  obtain rfl : q = q' := (Args.cons.inj parts.2).1
  let term := observe (inst (Rigid.includeTerm (localFrame Γ).arity K) (payload Γ))
  have inside : (k, action.act d.opening term) ∈
      d.firing.selection.made.zip (d.firing.opened action).produce := by
    change (_,_) ∈ d.selection.made.zip [_]
    rw [sel]
    exact List.mem_cons_self
  erw [d.firing.result_label_made (s := s.store) ad.1 inside]
  change instantiateObservation σ (instantiateObservation d.opening term) = label b _
  erw [instantiateObservation_comp]
  unfold term
  erw [continuation_at, value]
  exact congrArg observe (Rigid.include_inst b.arity K q).symm

/-- Precisely the two selected occurrences disappear. Every other
occurrence keeps its identity and its process at every solution. -/
theorem unchanged (d : (waiting c K).Choice O ext s.store.frame)
    (sel : d.selection = ⟨[j],[],[k]⟩)
    (ad : d.firing.Admits action s.store) :
    (d.firing.result action s.store).present = insert k ((s.present.erase d.own).erase j) ∧
      ∀ o ∈ s.present, o ≠ d.own → o ≠ j → Carries (d.firing.result action s.store) o (s.term o) := by
  constructor
  · ext o
    erw [mem_fire]
    change (o ∈ s.present ∧ o ∉ (d.own :: d.selection.taken).toFinset ∨ o ∈ d.selection.made.toFinset) ↔ _
    simp only [sel, List.mem_toFinset, List.mem_cons,
      Finset.mem_insert, Finset.mem_erase]
    tauto
  · intro o present _ _ b σ _
    have old : o ∉ d.firing.selection.made := fun h =>
      Finset.disjoint_left.mp ad.2.1.fresh (List.mem_toFinset.mpr h) present
    erw [d.firing.result_label_other (s := s.store) (X := action) old]
    change instantiateObservation σ (instantiateObservation (ext.weaken d.ext)
      (label ground (s.term o))) = _
    erw [instantiateObservation_comp, label_at]

/-- Receipt at this particular pair of occurrences, allowing all fresh
openings of the transform, not just the canonical opening. -/
def Awaited (s : Space Γ O) (i j k : O) (result : Process Γ) : Prop :=
  ∃ (c : Channel Γ) (K : Body Γ) (d : (waiting c K).Choice O ext s.store.frame),
    d.own = i ∧ d.selection = ⟨[j],[],[k]⟩ ∧ (waiting c K).Known s.store i ∧
    d.firing.Admits action s.store ∧ Carries (d.firing.result action s.store) k result

/-- The selected receive and send match the communication schema. -/
def Comm (s : Space Γ O) (i j k : O) (result : Process Γ) : Prop :=
  Ready s i j k ∧ ∃ (c : Channel Γ) (q : Process Γ) (K : Body Γ),
    s.term i = inpT c K ∧ s.term j = outT c q ∧ result = inst K q

theorem comm_iff_await (s : Space Γ O) (i j k : O) (result : Process Γ) :
    Comm s i j k result ↔ Awaited s i j k result := by
  constructor
  · rintro ⟨ready,c,q,K,input,output,rfl⟩
    have ad := admits s i j k ready c q K input output
    exact ⟨c,K,choose s i j k c K,rfl,rfl,
      (waiting c K).literal (congrArg (label ground) input),ad,
      produces (j := j) _ rfl ad output⟩
  · rintro ⟨c,K,d,rfl,sel,known,ad,answer⟩
    obtain ⟨b, σ, solution⟩ := ad.2.2.1
    obtain ⟨q, output, _⟩ := solves (b := b) d sel σ solution
    have input : s.term d.own = inpT c K := by
      have actual := known ground (action.id ground) (Interface.Frames.models_nil _)
      change label ground (inpT c K) = action.act (action.id ground) (label ground (s.term d.own)) at actual
      rw [action.act_id] at actual
      exact label_injective _ actual.symm
    have same := (answer b σ solution).symm.trans (produces d sel ad output b σ solution)
    refine ⟨⟨d.present (s := s.store) ad, ?_, ?_, ?_⟩,c,q,K,input,output,label_injective _ same⟩
    · apply ad.2.1.taken_subset
      change j ∈ (d.own :: d.selection.taken).toFinset
      simp [sel]
    · have nodup : (d.own :: d.selection.taken).Nodup := ad.1.2.1
      simpa [sel] using nodup
    · apply Finset.disjoint_left.mp ad.2.1.fresh
      change k ∈ d.selection.made.toFinset
      simp [sel]


/-- The selected transfer, including its whole frame of unconsumed
occurrences. -/
def Result (s : Space Γ O) (i j k : O) (p : Process Γ) (w : State (Terms sig) O) : Prop :=
  w.present = insert k ((s.present.erase i).erase j) ∧ Carries w k p ∧
    ∀ o ∈ s.present, o ≠ i → o ≠ j → Carries w o (s.term o)

theorem forward {p : Process Γ} (h : Comm s i j k p) :
    ∃ w, Step ext ∅ (language Γ).reads s.store w ∧ Result s i j k p w := by
  obtain ⟨c,K,d,rfl,sel,known,ad,answer⟩ := (comm_iff_await _ _ _ _ _).mp h
  have rest := unchanged d sel ad
  exact ⟨_, .inr ⟨waiting c K,⟨c,K,rfl⟩,d,known,ad,rfl⟩,rest.1,answer,rest.2⟩

theorem backward {w : State (Terms sig) O} (h : Step ext ∅ (language Γ).reads s.store w) :
    ∃ i j k p, Comm s i j k p ∧ Result s i j k p w := by
  rcases h with ⟨f,_,_⟩ | ⟨_,⟨c,K,rfl⟩,d,known,ad,rfl⟩
  · exact absurd f.member Program.notMem_empty
  obtain ⟨j,k,sel⟩ : ∃ j k, d.selection = ⟨[j],[],[k]⟩ := by
    have counts : 2 = (d.own :: d.selection.taken).length ∧
        0 = d.selection.read.length ∧ 1 = d.selection.made.length ∧ 0 = d.seen.length :=
      ad.1.2.2.2
    generalize d.selection = choices at *
    rcases choices with ⟨taken,read,made⟩
    obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp
      (show taken.length = 1 by simpa using counts.1.symm)
    obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp counts.2.2.1.symm
    obtain rfl : read = [] := List.length_eq_zero_iff.mp counts.2.1.symm
    change made = [k] at hk
    exact ⟨j,k,by rw [hj,hk]⟩
  obtain ⟨b, σ, solution⟩ := ad.2.2.1
  obtain ⟨q, output, _⟩ := solves (b := b) d sel σ solution
  have answer := produces d sel ad output
  have rest := unchanged d sel ad
  exact ⟨d.own,j,k,inst K q,(comm_iff_await _ _ _ _ _).mpr
    ⟨c,K,d,rfl,sel,known,ad,answer⟩,rest.1,answer,rest.2⟩

/-- Two chosen components, with separate identities even if their
surrounding parallel composition contains repeated copies. -/
def pair (input output : Process Γ) : Space Γ Nat :=
  ⟨{0,1},fun i => if i = 0 then input else output⟩

/-- A waiting firing in a parallel context. Selection is on representatives
of the source classes. The same multiset of other atoms occurs at both
ends. -/
def WaitingStep (a b : Process Γ) : Prop :=
  ∃ (input output result : Process Γ) (others : Multiset (Cls Γ Srt.pr)),
    atoms a = cls output ::ₘ cls input ::ₘ others ∧
      Awaited (pair input output) 0 1 2 result ∧ atoms b = atoms result + others

open scoped Classical in
/-- Exactly the steps of the authored strict communication calculus,
including parallel congruence and the equations of that presentation. -/
theorem strict_iff (a b : Process Γ) : Steps strictRules a b ↔ WaitingStep a b := by
  constructor
  · intro step
    rcases steps_inversion (rest := []) (.inl rfl) step with
      ⟨c,q,K,others,hs,ht⟩ | ⟨bad,_⟩
    · refine ⟨inpT c K,outT c q,inst K q,others,hs, (comm_iff_await _ _ _ _ _).mp ?_,ht⟩
      exact ⟨⟨by simp [pair],by simp [pair],by decide,by simp [pair]⟩,c,q,K,rfl,rfl,rfl⟩
    · cases bad
  · rintro ⟨input,output,result,others,hs,waiting,ht⟩
    obtain ⟨_, c,q,K,recv,send,rfl⟩ := (comm_iff_await _ _ _ _ _).mpr waiting
    change input = inpT c K at recv
    change output = outT c q at send
    rw [recv,send] at hs
    have split : atoms a = commConsume (c,q,K) + others := by
      rw [hs,commConsume,Multiset.cons_add,Multiset.cons_add,zero_add]
    refine (strict_step_iff _ _).mpr ⟨(),(c,q,K),?_,?_⟩
    · change commConsume (c,q,K) + 0 ≤ atoms a
      rw [split, add_zero]
      exact le_add_of_nonneg_right (Multiset.zero_le _)
    · change atoms b = atoms a - commConsume (c,q,K) + commProduce (c,q,K)
      rw [split,add_tsub_cancel_left,ht,add_comm]
      rfl

/-- A continuation under a second receive can still refer to the first
payload. A capture by the inner input would give a different result. -/
theorem nested (c : Channel []) (q : Process []) :
    let K := inpT (weaken c) (.var (.succ .zero))
    Awaited (pair (inpT c K) (outT c q)) 0 1 2 (inpT c (weaken q)) := by
  intro K
  refine (comm_iff_await _ _ _ _ _).mp
    ⟨⟨by simp [pair],by simp [pair],by decide,by simp [pair]⟩,c,q,K,rfl,rfl,?_⟩
  change inpT c (weaken q) = inpT (inst (weaken c) q) (weaken q)
  rw [inst_weaken]

theorem not_captured (c : Channel []) :
    let K := inpT (weaken c) (.var (.succ .zero))
    ¬ Awaited (pair (inpT c K) (outT c nilT)) 0 1 2 (inpT c (.var .zero)) := by
  intro K h
  obtain ⟨_,ch,q,body,recv,send,result⟩ := (comm_iff_await _ _ _ _ _).mpr h
  obtain ⟨rfl,rfl⟩ := input_injective (show inpT c K = inpT ch body from recv)
  have parts := Args.cons.inj (eq_of_heq (Term.op.inj (show outT c nilT = outT c q from send)).2)
  obtain rfl : q = nilT := (Args.cons.inj parts.2).1.symm
  exact nomatch (input_injective (show inpT c (.var .zero) =
    inpT (inst (weaken c) nilT) (weaken (nilT : Process [])) from result)).2

theorem wrong_channel {c d : Channel Γ} (different : c ≠ d) (K : Body Γ) (q result : Process Γ) :
    ¬ Awaited (pair (inpT c K) (outT d q)) 0 1 2 result := by
  intro h
  obtain ⟨_,ch,q',body,recv,send,_⟩ := (comm_iff_await _ _ _ _ _).mpr h
  obtain ⟨rfl,_⟩ := input_injective (show inpT c K = inpT ch body from recv)
  exact different (Args.cons.inj (eq_of_heq (Term.op.inj (show outT d q = outT c q' from send)).2)).1.symm

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting.Waiting
