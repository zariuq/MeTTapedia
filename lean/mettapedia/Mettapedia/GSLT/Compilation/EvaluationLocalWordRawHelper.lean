module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordRootExecution

/-! # Projecting instantiated native helper firings to demand transfers

The physical tags distinguish more values than the reference row algebra.
This projection is used for soundness. A canonical encoded object has its
exact reference row, and grounding a recognized helper template commutes
with projection under one assignment shared by all reads and writes.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.RawHelper
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic
open Uniform.DemandTransformation
open Guest.Readback (dataTerm dataForm portWith PortKind Transfer)
open Frames (substitute substitute_form)
open Publication (form)
open RootRewritesOnTheStep (labelCode)

def ground (t : Tm) := inst (fun _ => Expr.name 0) t

/-- Unrecognized constructors retain their children. Matching and
publication still inspect the physical subject. Keeping this size
information bounds even malformed rows over a fixed alphabet. -/
def combine (tag : String) (values : List Expr) :=
  ((dataForm tag (values.map toTerm)).map ground).getD (values.foldr Expr.app (.name 0))

def project : Atom → Expr
  | .expression (.symbol h :: xs) => combine h (xs.attach.map fun x => project x.val)
  | .expression xs => .code ((xs.attach.map fun x => project x.val).foldr Expr.app (.name 0))
  | a => ((dataTerm a).map ground).getD (.name 0)
termination_by a => sizeOf a
decreasing_by all_goals have := List.sizeOf_lt_of_mem x.property; simp_wf; omega

theorem project_form (h : String) (xs : List Atom) : project (form h xs) = combine h (xs.map project) := by
  simp [form,project]

theorem combine_inst {h xs t} (ok : dataForm h xs = some t) (θ : Nat → Expr) :
    combine h (xs.map (inst θ)) = inst θ t := by
  unfold dataForm at ok; split at ok <;> cases ok <;>
    simp [combine,dataForm,ground,RootRewritesOnTheStep.inst_appTerm,RootRewritesOnTheStep.inst_symTerm,inst_toTerm]
  change Expr.code (inst _ (toTerm _)) = Expr.code _
  rw [inst_toTerm]; rfl

private theorem mapped {X Y Z : Type} (decode : X → Option Y) (observe : X → Z) (meaning : Y → Z)
    (xs : List X) {ys} (ok : xs.mapM decode = some ys)
    (agree : ∀ x ∈ xs, ∀ y, decode x = some y → observe x = meaning y) :
    xs.map observe = ys.map meaning := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    cases head : decode x with
    | none => simp [List.mapM_cons,head] at ok
    | some y =>
      cases rest : xs.mapM decode with
      | none => simp [List.mapM_cons,head,rest] at ok
      | some zs =>
        obtain rfl : y :: zs = ys := by simpa [List.mapM_cons,head,rest] using ok
        exact congrArg₂ List.cons (agree x List.mem_cons_self _ head)
          (ih rest (fun v mem => agree v (List.mem_cons_of_mem _ mem)))

noncomputable def env (σ : String → Atom) (id : Nat) : Expr := by
  classical
  exact if found : ∃ k, labelCode k = id then project (σ found.choose) else .name 0

private theorem env_name (σ : String → Atom) (k : String) : env σ (labelCode k) = project (σ k) := by
  have found : ∃ s, labelCode s = labelCode k := ⟨k,rfl⟩
  simp only [env,dite_eq_left found,RootRewritesOnTheStep.labelCode_injective found.choose_spec]

theorem data_ground {a : Atom} {t : Tm} (known : dataTerm a = some t) (σ : String → Atom) :
    project (substitute σ a) = inst (env σ) t := by
  cases a with
  | var k =>
    obtain rfl : (Mettapedia.Logic.LP.Term.var (labelCode k) : Tm) = t := by simpa [dataTerm] using known
    rw [Frames.substitute_var]
    exact (env_name σ k).symm
  | symbol s =>
    simp only [Frames.substitute_symbol,project,known,Option.map_some,Option.getD_some]
    rw [dataTerm] at known
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp known
    rfl
  | grounded v =>
    have unchanged : substitute σ (.grounded v) = .grounded v := by simp [substitute]
    simp only [unchanged,project,known,Option.map_some,Option.getD_some]
    cases v <;> simp [dataTerm] at known
    subst t; rfl
  | expression xs =>
    cases xs with
    | nil => simp [dataTerm] at known
    | cons hd tail =>
      cases hd with
      | symbol tag =>
        rw [show (Atom.expression (.symbol tag :: tail)) = form tag tail from rfl,Payload.read_form] at known
        obtain ⟨terms,decoded,built⟩ := Option.bind_eq_some_iff.mp known
        change project (substitute σ (form tag tail)) = _
        rw [substitute_form,project_form,List.map_map]
        have children := mapped dataTerm (project ∘ substitute σ) (inst (env σ)) tail decoded
          (fun x member y code => data_ground code σ)
        rw [children]
        exact combine_inst built _
      | _ => simp [dataTerm] at known
termination_by sizeOf a
decreasing_by subst_vars; have := List.sizeOf_lt_of_mem member; simp_wf; omega

theorem id_sub : ∀ a : Atom, substitute Atom.var a = a
  | .var _ => by simp
  | .symbol _ => by simp
  | .grounded _ => by simp [substitute]
  | .expression xs => by
    rw [substitute]; congr 1
    apply List.ext_getElem (by simp)
    intro i _ good
    simp only [List.getElem_map,List.getElem_attach]
    exact id_sub xs[i]
termination_by a => sizeOf a
decreasing_by have := List.sizeOf_lt_of_mem (List.getElem_mem good); simp_wf; omega

theorem project_raw (t : Mettapedia.OSLF.MeTTaIL.Syntax.Pattern) :
    project (Payload.raw t) = RootRewritesOnTheStep.encode t := by
  simpa only [id_sub,inst_toTerm] using data_ground (Payload.raw_read t) Atom.var

/-- The selected projection agrees with the existing object codec exactly. -/
theorem project_public (t : Mettapedia.OSLF.MeTTaIL.Syntax.Pattern) :
    project (Payload.publicObject t) = RootRewritesOnTheStep.encode t.eraseBinderMetadata :=
  project_raw t.eraseBinderMetadata

def atKind : PortKind → List Atom → Option Expr
  | .request,[.symbol r,x] => return demand (← Guest.Readback.relationId r) (project x)
  | .reply,[.symbol r,x,y] => return answer (← Guest.Readback.relationId r) (project x) (project y)
  | .stage i j,xs => some (supplementary (Nat.pair i j) ((xs.map project).foldr Expr.app (.sym 0)))
  | _,_ => none

def row (p : List Clause) : Atom → Option Expr
  | .expression (.symbol h :: xs) => do (← Guest.Readback.portKind p h) |> (atKind · xs)
  | _ => none

private theorem listTerm (θ : Nat → Expr) (xs : List Tm) :
    inst θ (Uniform.EquationRules.listTerm xs) = (xs.map (inst θ)).foldr Expr.app (.sym 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (Expr.app (inst θ x)) ih

private theorem kind_ground {k : PortKind} {xs t} (ok : k.decode dataTerm xs = some t) (σ : String → Atom) :
    atKind k (xs.map (substitute σ)) = some (inst (env σ) t) := by
  cases k with
  | request =>
    unfold PortKind.decode at ok
    split at ok <;> try contradiction
    rename_i r x
    obtain ⟨id,rel,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨x',got,back⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj back
    simp [atKind,rel,data_ground got σ]
  | reply =>
    unfold PortKind.decode at ok
    split at ok <;> try contradiction
    rename_i r x y
    obtain ⟨id,rel,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨x',one,tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨y',two,back⟩ := Option.bind_eq_some_iff.mp tail
    obtain rfl := Option.some.inj back
    simp [atKind,rel,data_ground one σ,data_ground two σ]
  | stage i j =>
    obtain ⟨terms,parsed,back⟩ := Option.bind_eq_some_iff.mp ok
    obtain rfl := Option.some.inj back
    have same := mapped dataTerm (project ∘ substitute σ) (inst (env σ)) xs parsed (fun _ _ _ hit => data_ground hit σ)
    simp only [atKind,List.map_map,same,inst_supplementaryRow,listTerm]

theorem row_ground {p : List Clause} {a : Atom} {t : Tm} (known : portWith dataTerm p a = some t) (σ : String → Atom) :
    row p (substitute σ a) = some (inst (env σ) t) := by
  unfold portWith at known
  split at known <;> try contradiction
  rename_i h xs
  obtain ⟨kind,tag,fields⟩ := Option.bind_eq_some_iff.mp known
  change row p (substitute σ (form h xs)) = _
  rw [substitute_form]
  simpa [form,row,tag] using kind_ground fields σ

private theorem mapM_agrees {X Y Z : Type} (decode : X → Option Y) (apply_ : X → Option Z) (meaning : Y → Z)
    (xs : List X) {ys} (done_ : xs.mapM decode = some ys)
    (sound : ∀ x ∈ xs, ∀ y, decode x = some y → apply_ x = some (meaning y)) :
    xs.mapM apply_ = some (ys.map meaning) := by
  induction xs generalizing ys with
  | nil => cases done_; rfl
  | cons x xs ih =>
    cases a : decode x with
    | none => simp [List.mapM_cons,a] at done_
    | some y =>
      cases b : xs.mapM decode with
      | none => simp [List.mapM_cons,a,b] at done_
      | some zs =>
        obtain rfl : y :: zs = ys := by simpa [List.mapM_cons,a,b] using done_
        simp [List.mapM_cons,sound x List.mem_cons_self _ a,ih b (fun v mem => sound v (List.mem_cons_of_mem _ mem))]

theorem mapM_member {X Y : Type} {decode : X → Option Y} {xs : List X} {ys : List Y} (done_ : xs.mapM decode = some ys)
    {x : X} (mem : x ∈ xs) : ∃ y ∈ ys, decode x = some y := by
  induction xs generalizing ys with
  | nil => cases mem
  | cons a xs ih =>
    cases h : decode a with
    | none => simp [List.mapM_cons,h] at done_
    | some v =>
      cases tail : xs.mapM decode with
      | none => simp [List.mapM_cons,h,tail] at done_
      | some rest =>
        obtain rfl : v :: rest = ys := by simpa [List.mapM_cons,h,tail] using done_
        obtain rfl | inTail := List.mem_cons.mp mem
        · exact ⟨v,List.mem_cons_self,h⟩
        · obtain ⟨y,inside,known⟩ := ih tail inTail; exact ⟨y,List.mem_cons_of_mem _ inside,known⟩

/-- An actual ground helper firing has a single corresponding instance in
the independently decoded table. All reads and its one write project under
one register assignment. The enclosing controller may be running. -/
theorem firing {p n text table} (image : Frames.Inspected p n text)
    (decoded : Guest.Readback.read n image.rows = some table) (f : SetExecution.Firing image.rows)
    (help : Guest.Readback.helper f.command = true) :
    ∃ g : Guest.Readback.Firing table,
      f.reads.mapM (row (Guest.program n)) = some g.read ∧
      [f.made].mapM (row (Guest.program n)) = some g.write := by
  obtain ⟨src,inside,σ,instanced⟩ := f.present
  obtain ⟨c,parsed,_⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp image.publication src inside)
  obtain rfl := Publication.parsed parsed
  have fixed : Guest.Readback.helper (substitute σ c.syntax) = Guest.Readback.helper c.syntax := by
    cases c <;> simp only [Publication.Cmd.syntax,substitute_form,Frames.substitute_symbol,List.map_cons,List.map_nil] <;> rfl
  have special := fixed ▸ (instanced.symm ▸ help : Guest.Readback.helper (substitute σ c.syntax) = true)
  obtain ⟨transfer,listed,found⟩ := mapM_member decoded (List.mem_filter.mpr ⟨inside,special⟩)
  have instr := f.instruction
  rw [←instanced] at instr
  obtain ⟨inRows,outRow⟩ := Publication.ground_ports c σ instr
  cases c with
  | plan | beta => contradiction
  | apart => simp [Publication.Cmd.syntax,form,Guest.Readback.decoder] at found
  | transfer name reads output =>
    obtain ⟨ts,inputs,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨u,last,built⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj built
    let resolved := ({ reads := ts, made := [u] } : Transfer).ground (env σ)
    refine ⟨⟨resolved.1,resolved.2,_,listed,env σ,rfl⟩,?_,?_⟩
    · rw [inRows]
      change (reads.map (substitute σ)).mapM _ = some _
      rw [List.mapM_map]
      exact mapM_agrees _ _ _ reads inputs (fun x _ y ok => row_ground ok σ)
    · rw [outRow]
      change [substitute σ output].mapM _ = some [(inst (env σ) u)]
      simp [row_ground last σ]

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.RawHelper
