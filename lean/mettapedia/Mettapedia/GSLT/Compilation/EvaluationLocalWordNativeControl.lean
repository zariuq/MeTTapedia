module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordNativeSubstitution
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordProgress

/-! # Constructing administrative rows of a checked controller

Plan facts and the beta declaration are present independently of the seed.
Entry, return, skip, request and publication below fire installed rules
on ground values. Commit joins a physical answer to its own input row.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.NativeControl
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
open Control.LocalStrategy (Word)
open Frames (substitute substitute_form)
open Publication (Cmd form)
open PortRules (str state cons)
open Payload (publicObject nat)
open RootExecution (request eval)
open Sites (word log)
open SetExecution (Firing consequence Instruction)
open SestoftAgreement (Active Laws)
open Control.Sestoft (Term)
variable {p : Program} {n : Beta.Names} {text : String}

def ret (v k fuel w : Atom) := form "w-ret" [v,k,fuel,w]
def doneRow (v w : Atom) := form "w-done" [v,w]

def Table (rows : List Atom) (seed : Finset Atom) := SetStoreClosure.closure (consequence (code := rows)) seed

theorem fired {rows seed} (f : Firing rows) (ready : ∀ a ∈ f.reads, a ∈ Table rows seed) : f.made ∈ Table rows seed :=
  SetStoreClosure.closure_closed _ _ f ⟨fun _ h => ready _ (List.mem_toFinset.mp h),Finset.mem_singleton_self _⟩

theorem chain {rows seed k q hist j v} (path : Threads.Chain rows (fun _ => Table rows seed) k q hist j v)
    (start : q ∈ Table rows seed) : v ∈ Table rows seed := by
  induction path with
  | start => exact start
  | wait _ ih => exact ih
  | fire prior f only side _ ih =>
    apply fired f
    intro a needed
    cases active : Publication.isControl a with
    | false => exact side a needed active
    | true =>
      have present := List.mem_filter.mpr ⟨needed,active⟩
      rw [only] at present
      obtain rfl := List.mem_singleton.mp present
      exact ih

theorem unary {rows seed x y tag} (rule : PortRules.Licensed rows tag x y) (input : x ∈ Table rows seed) : y ∈ Table rows seed := by
  obtain ⟨f,_,reads,rfl⟩ := rule
  exact fired f (fun a h => (List.mem_singleton.mp (reads ▸ h)) ▸ input)

inductive Admin where | enter | free | bound | finish | publish | exhausted | ask | skip

def administrative (op : Admin) (r : String → Atom) : Cmd :=
  let m := r "mode"
  let k := r "stack"
  let f := r "fuel"
  let w := r "history"
  let t := r "subject"
  let obj := form "ap" [r "head",r "args"]
  match op with
  | .enter => .transfer "words.enter" [eval m obj k f w,form "w-plan" [m,r "head",r "ops"]] (state m obj (r "ops") k f w)
  | .free => .transfer "words.free" [eval m (form "fv" [r "name"]) k f w] (ret (form "fv" [r "name"]) k f w)
  | .bound => .transfer "words.bound" [eval m (form "bv" [r "index"]) k f w] (ret (form "bv" [r "index"]) k f w)
  | .finish => .transfer "words.end" [state m t (.symbol "nil") k f w] (ret t k f w)
  | .publish => .transfer "words.halt" [ret t (.symbol "halt") f w] (doneRow t w)
  | .exhausted => .transfer "words.budget" [request m t k (.symbol "z") w] (form "w-pending" [t,w])
  | .ask => .transfer "words.ask" [request m t k (form "s" [f]) w] (RootExecution.ask t)
  | .skip => .apart "words.nonapp" [form "w-beta" [r "app",r "lam"],state m obj (cons (.symbol "root") (r "rest")) k f w]
      (state m obj (r "rest") k f w) (r "head") (r "app")

private theorem admin_mem (op : Admin) : (administrative op Atom.var).syntax ∈ Protocol.rules := by cases op <;> decide
theorem admin_ground (op : Admin) (σ : String → Atom) :
    substitute σ (administrative op Atom.var).syntax = (administrative op σ).syntax := by
  cases op <;> simp [administrative,Cmd.syntax,eval,ret,doneRow,state,request,RootExecution.ask,cons]

private theorem transfer (image : Frames.Inspected p n text) (seed : Finset Atom) (op : Admin) (σ : String → Atom)
    {reads out} (typed : isGroundAtom (administrative op σ).syntax = true)
    (instr : Instruction (administrative op σ).syntax reads out) (ready : ∀ x ∈ reads, x ∈ Table image.rows seed) :
    out ∈ Table image.rows seed := by
  obtain ⟨f,_,ins,rfl⟩ := Guards.fire_static image (.inl (admin_mem op)) ⟨σ,admin_ground ..⟩ typed instr
  exact fired f (ins ▸ ready)

private theorem data_fact (image : Frames.Inspected p n text) (seed : Finset Atom) (fact : Atom)
    (member : ∀ generated, Frames.completeProgram p n = some generated → fact ∈ generated)
    (kind : Instruction fact [] fact) (typed : isGroundAtom fact = true) : fact ∈ Table image.rows seed := by
  obtain ⟨code,built,_⟩ := (Frames.checkComplete_iff ..).mp image.complete
  let f : Firing image.rows := ⟨fact,(image.instances built _).mpr ⟨fact,member _ built,Atom.var,RawHelper.id_sub fact⟩,
    typed,[],fact,kind⟩
  exact fired f (by simp [f])

private theorem library_data {p n code fact} (built : Frames.completeProgram p n = some code)
    (member : fact = Protocol.betaFact n ∨ fact ∈ Inventory.expectedPlans p) : fact ∈ code := by
  cases lib : Guest.Wire.rules n with
  | none => simp [Frames.completeProgram,lib,bind,Option.bind] at built
  | some chunks =>
    obtain rfl := Option.some.inj (by simpa only [Frames.completeProgram,lib,bind,Option.bind,pure] using built)
    rcases member with rfl | mem <;> simp_all

private theorem lookup_mem {A : Type} {xs : List (String × A)} {key v} (found : xs.lookup key = some v) : (key,v) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons hd tl ih =>
    obtain ⟨h,a⟩ := hd
    by_cases eq : h = key
    · subst h
      obtain rfl : a = v := by simpa [List.lookup] using found
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm eq)] using found))

theorem plan (image : Frames.Inspected p n text) (seed : Finset Atom) {m d head items}
    (mode : p.catalogue.lookup m = some d) (decl : d.rows.lookup head = some items) :
    form "w-plan" [str m,str head,word m items] ∈ Table image.rows seed := by
  apply data_fact image seed (form "w-plan" [str m,str head,word m items]) _ (.plan _) (by simp)
  intro code built
  apply library_data built
  exact Or.inr (List.mem_flatMap.mpr ⟨(m,d),lookup_mem mode,List.mem_map_of_mem (lookup_mem decl)⟩)

theorem beta (image : Frames.Inspected p n text) (seed : Finset Atom) : Protocol.betaFact n ∈ Table image.rows seed :=
  data_fact image seed _ (fun _ b => library_data b (.inl rfl)) (.beta _) (by change isGroundAtom (form "w-beta" [str _,str _]) = true; simp)

def work (m : String) (t : Pattern) (w : Word) (k : Atom) (fuel : Nat) (hist : List Pattern) :=
  match t with
  | .fvar _ | .bvar _ => ret (publicObject t) k (nat fuel) (log hist)
  | _ => state (str m) (publicObject t) (word m w) k (nat fuel) (log hist)

theorem entry {s} (image : Frames.Inspected p (SestoftAgreement.names s) text) (law : Laws p s) (seed : Finset Atom)
    {m : String} (mode : Active p m) {t : Pattern} (well : Term s t) (k : Atom) (kg : isGroundAtom k = true) (fuel : Nat) (hist : List Pattern)
    (input : eval (str m) (publicObject t) k (nat fuel) (log hist) ∈ Table image.rows seed) :
    work m t (p.interface.word m t) k fuel hist ∈ Table image.rows seed := by
  obtain ⟨reading,rfl,active⟩ := mode
  obtain ⟨d,known⟩ := Option.isSome_iff_exists.mp active
  have library := law.mode reading d known
  let σ (h args ops : Atom) : String → Atom
    | "mode" => str reading.key | "stack" => k | "fuel" => nat fuel | "history" => log hist
    | "head" => h | "name" => h | "index" => h | "args" => args | _ => ops
  have onApp {head : String} {xs : List Pattern} {word_ : Word} (selected : d.rows.lookup head = some word_)
      (loaded : eval (str reading.key) (publicObject (.apply head xs)) k (nat fuel) (log hist) ∈ Table image.rows seed) :
      work reading.key (.apply head xs) (p.interface.word reading.key (.apply head xs)) k fuel hist ∈ Table image.rows seed := by
    have instructions : p.interface.word reading.key (.apply head xs) = word_ := by
      simp [Program.interface,Program.strategies,Strategies.interface,Strategies.word,known,selected]
    rw [instructions]
    let operands := PortRules.cells (xs.map publicObject)
    let ops := word reading.key word_
    simp only [work,Payload.public_app] at loaded ⊢
    apply transfer image seed .enter (σ (str head) operands ops) (reads := [eval (str reading.key) (PortRules.object head (xs.map publicObject)) k (nat fuel) (log hist),form "w-plan" [str reading.key,str head,ops]])
    · simp [administrative,Cmd.syntax,σ,operands,ops,eval,state,kg]
    · exact .transfer _ _ _
    · intro a mem
      rcases (by simpa using mem : a = _ ∨ a = _) with rfl | rfl
      · exact loaded
      · exact plan image seed known selected
  cases well with
  | free x =>
    apply transfer image seed .free (σ (str x) (.symbol "nil") (.symbol "nil"))
    · simp [administrative,Cmd.syntax,σ,eval,ret,kg]
    · exact .transfer _ _ _
    · intro a mem; obtain rfl := List.mem_singleton.mp mem; exact input
  | bound i =>
    apply transfer image seed .bound (σ (nat i) (.symbol "nil") (.symbol "nil"))
    · simp [administrative,Cmd.syntax,σ,eval,ret,kg]
    · exact .transfer _ _ _
    · intro a mem; obtain rfl := List.mem_singleton.mp mem; exact input
  | ok => exact onApp library.2.1 input
  | abs => exact onApp library.2.2.2.1 input
  | apply => exact onApp library.2.2.1 input

theorem finish (image : Frames.Inspected p n text) (seed : Finset Atom) (m : String) (t : Pattern)
    (k : Atom) (kg : isGroundAtom k = true) (fuel : Nat) (hist : List Pattern)
    (input : work m t [] k fuel hist ∈ Table image.rows seed) :
    ret (publicObject t) k (nat fuel) (log hist) ∈ Table image.rows seed := by
  let σ : String → Atom
    | "mode" => str m | "stack" => k | "fuel" => nat fuel | "history" => log hist | _ => publicObject t
  have act (held : state (str m) (publicObject t) (.symbol "nil") k (nat fuel) (log hist) ∈ Table image.rows seed) :
      ret (publicObject t) k (nat fuel) (log hist) ∈ Table image.rows seed := by
    apply transfer image seed .finish σ
    · simp [administrative,Cmd.syntax,σ,state,ret,kg]
    · exact .transfer _ _ _
    · intro a h; obtain rfl := List.mem_singleton.mp h; exact held
  cases t <;> first | exact input | exact act input

theorem publish (image : Frames.Inspected p n text) (seed : Finset Atom) (t : Pattern) (fuel : Nat) (hist : List Pattern)
    (held : ret (publicObject t) (.symbol "halt") (nat fuel) (log hist) ∈ Table image.rows seed) :
    doneRow (publicObject t) (log hist) ∈ Table image.rows seed := by
  let σ : String → Atom
    | "subject" => publicObject t | "fuel" => nat fuel | _ => log hist
  apply transfer image seed .publish σ
  · simp [administrative,Cmd.syntax,σ,ret,doneRow]
  · exact .transfer _ _ _
  · intro a h; obtain rfl := List.mem_singleton.mp h; exact held

theorem budgetStop (image : Frames.Inspected p n text) (seed : Finset Atom) (m : String) (t : Pattern)
    (k : Atom) (kg : isGroundAtom k = true) (hist : List Pattern)
    (held : request (str m) (publicObject t) k (nat 0) (log hist) ∈ Table image.rows seed) :
    form "w-pending" [publicObject t,log hist] ∈ Table image.rows seed := by
  let σ : String → Atom
    | "subject" => publicObject t | "mode" => str m | "stack" => k | _ => log hist
  apply transfer image seed .exhausted σ
  · simp [administrative,Cmd.syntax,σ,request,kg]
  · exact .transfer _ _ _
  · intro a h; obtain rfl := List.mem_singleton.mp h; exact held

theorem issue (image : Frames.Inspected p n text) (seed : Finset Atom) (m : String) (t : Pattern)
    (k : Atom) (kg : isGroundAtom k = true) (fuel : Nat) (hist : List Pattern)
    (req : request (str m) (publicObject t) k (nat (fuel+1)) (log hist) ∈ Table image.rows seed) :
    RootExecution.ask (publicObject t) ∈ Table image.rows seed := by
  let σ : String → Atom
    | "mode" => str m | "subject" => publicObject t | "stack" => k | "fuel" => nat fuel | _ => log hist
  apply transfer image seed .ask σ
  · simp [administrative,Cmd.syntax,σ,request,RootExecution.ask,kg]
  · exact .transfer _ _ _
  · intro a h; obtain rfl := List.mem_singleton.mp h; exact req

theorem contraction {reading} (image : Frames.CheckedReading reading text) (seed : Finset Atom) (m : String)
    {t v w} (root : (w,v) ∈ image.source.program.interface.roots t) (k : Atom) (kg : isGroundAtom k = true)
    (fuel : Nat) (hist : List Pattern)
    (req : request (str m) (publicObject t) k (nat (fuel+1)) (log hist) ∈ Table image.installed.rows seed) :
    eval (str m) (publicObject v) k (nat fuel) (log (t :: hist)) ∈ Table image.installed.rows seed := by
  have issued := issue image.installed seed m t k kg fuel hist req
  have answer := DemandReplay.root_responds image root seed issued
  let out := eval (str m) (publicObject v) k (nat fuel) (cons (publicObject t) (log hist))
  have commit := RootExecution.commit_iff image.installed (str m) (publicObject t) k (nat fuel) (log hist) (publicObject t) (publicObject v) out
  obtain ⟨f,_,inputs,made⟩ := commit.mpr ⟨rfl,rfl,by simp [Cmd.syntax,request,RootExecution.answer,out,eval,cons,kg]⟩
  change out ∈ Table image.installed.rows seed
  rw [←made]
  apply fired f
  intro a h; rw [inputs] at h
  rcases (by simpa using h : a = _ ∨ a = _) with rfl | rfl
  · exact req
  · exact answer

private theorem skip_nonapp (image : Frames.Inspected p n text) (seed : Finset Atom) (m h : String) (xs : List Pattern)
    (apart : h ≠ n.application) (tail : Word) (k : Atom) (kg : isGroundAtom k = true) (fuel : Nat) (hist : List Pattern)
    (input : work m (.apply h xs) (.root :: tail) k fuel hist ∈ Table image.rows seed) :
    work m (.apply h xs) tail k fuel hist ∈ Table image.rows seed := by
  let σ : String → Atom
    | "mode" => str m | "stack" => k | "head" => str h | "args" => PortRules.cells (xs.map publicObject)
    | "fuel" => nat fuel | "history" => log hist | "rest" => word m tail | "app" => str n.application | _ => str n.abstraction
  simp only [work,Payload.public_app] at input ⊢
  apply transfer image seed .skip σ (reads := [Protocol.betaFact n,state (str m) (PortRules.object h (xs.map publicObject)) (cons (.symbol "root") (word m tail)) k (nat fuel) (log hist)])
  · simp [administrative,Cmd.syntax,σ,state,cons,kg]
  · exact .apart _ _ _ (str h) (str n.application) (by simpa [str] using apart)
  · intro a h
    rcases (by simpa using h : a = _ ∨ a = _) with rfl | rfl
    · exact beta image seed
    · exact input

theorem app_root_present {s} {f : Pattern} (well : Term s f) (a : Pattern) :
    (Beta.contractum (SestoftAgreement.names s) (Control.Sestoft.app s f a)).isEmpty = false ↔
      p.interface.hasHead f "Lam" = true := by
  have shape : Beta.BinderShape (SestoftAgreement.names s) f := by
    cases well <;> simp [Beta.BinderShape,SestoftAgreement.names,Control.Sestoft.app,Control.Sestoft.lam]
  have eq := (Beta.head_exact_iff (SestoftAgreement.names s) f a).mpr shape
  cases f <;> exact eq.symm

theorem rootMiss {s} (image : Frames.Inspected p (SestoftAgreement.names s) text) (law : Laws p s)
    (seed : Finset Atom) (m : String) {t : Pattern} (typed : Term s t) (tail : Word) (k : Atom) (kg : isGroundAtom k = true)
    (fuel : Nat) (hist : List Pattern) (miss : p.interface.roots t = [])
    (input : work m t (.root :: tail) k fuel hist ∈ Table image.rows seed) : work m t tail k fuel hist ∈ Table image.rows seed := by
  cases typed with
  | free | bound => exact input
  | ok | abs => exact skip_nonapp image seed m _ _ (by simp [SestoftAgreement.names]) tail k kg fuel hist input
  | @apply f a ft at_ =>
    have notLam : p.interface.hasHead f "Lam" = false := by
      cases tag : p.interface.hasHead f "Lam" with
      | false => rfl
      | true =>
        have yes := (app_root_present (p := p) ft a).mpr tag
        rw [←law.scan,miss] at yes; contradiction
    obtain ⟨_,path⟩ := RootExecution.select image ft a m tail k kg fuel hist (fun _ => Table image.rows seed) 0
    rw [notLam] at path
    exact chain path input

theorem rootHit {s} (image : Frames.Inspected p (SestoftAgreement.names s) text) (law : Laws p s)
    (seed : Finset Atom) (m : String) {t : Pattern} (typed : Term s t) (tail : Word) (k : Atom) (kg : isGroundAtom k = true)
    (fuel : Nat) (hist : List Pattern) {e es} (found : p.interface.roots t = e :: es)
    (input : work m t (.root :: tail) k fuel hist ∈ Table image.rows seed) :
    request (str m) (publicObject t) k (nat fuel) (log hist) ∈ Table image.rows seed := by
  cases typed with
  | @apply f a ft at_ =>
    have yes : p.interface.hasHead f "Lam" = true := (app_root_present (p := p) ft a).mp (by rw [←law.scan,found]; rfl)
    obtain ⟨_,path⟩ := RootExecution.select image ft a m tail k kg fuel hist (fun _ => Table image.rows seed) 0
    rw [yes] at path; exact chain path input
  | free | bound | ok | abs =>
    rw [law.scan] at found
    cases s <;> contradiction

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.NativeControl
