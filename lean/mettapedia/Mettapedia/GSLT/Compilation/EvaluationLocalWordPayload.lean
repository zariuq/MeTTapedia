module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordPortExecution

/-! # The public object payload shared by frames and beta queries

The native reader erases binder displays and then encodes the object as
a ground atom. Reading this atom back through the independent helper decoder
gives the existing semantic object encoding. Head tags, list cells, labels,
binder arities, collection kinds and optional tails keep their own wire forms.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Payload
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.PatternCode (collectionCode)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic
open Guest.Readback (dataTerm dataForm)
open PortRules (str cells)
open Publication (form)
open RootRewritesOnTheStep (encode encodeList numeral optionRow namesRow labelCode)

def nat : Nat → Atom
  | 0 => .symbol "z"
  | n+1 => form "s" [nat n]

def opt : Option String → Atom
  | none => .symbol "none"
  | some s => form "some" [str s]

def collection : CollType → Atom
  | .vec => .symbol "vec" | .hashBag => .symbol "bag" | .hashSet => .symbol "set"

mutual
  def raw : Pattern → Atom
    | .fvar s => form "fv" [str s]
    | .bvar i => form "bv" [nat i]
    | .apply h xs => form "ap" [str h,args xs]
    | .lambda d b => form "lam" [opt d,raw b]
    | .multiLambda k ds b => form "mlam" [nat k,cells (ds.map str),raw b]
    | .subst b x => form "sub" [raw b,raw x]
    | .collection k xs rest => form "coll" [collection k,args xs,opt rest]
  def args : List Pattern → Atom
    | [] => .symbol "nil"
    | x :: xs => form "cell" [raw x,args xs]
end

def publicObject (t : Pattern) := raw t.eraseBinderMetadata

theorem args_cells (xs : List Pattern) : args xs = cells (xs.map raw) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (fun tail => form "cell" [raw x,tail]) ih

@[simp] theorem public_app (h : String) (xs : List Pattern) :
    publicObject (.apply h xs) = PortRules.object h (xs.map publicObject) := by
  simp [publicObject,raw,args_cells,PortRules.object,Pattern.eraseBinderMetadata,List.map_map,Function.comp_def]
  rfl

@[simp] theorem public_lam (display : Option String) (b : Pattern) :
    publicObject (.lambda display b) = form "lam" [.symbol "none",publicObject b] := rfl

theorem read_form (h : String) (xs : List Atom) :
    dataTerm (form h xs) = (xs.mapM dataTerm).bind (dataForm h) := by
  rw [form,dataTerm]
  congr 1
  change xs.attach.mapM (dataTerm ∘ Subtype.val) = xs.mapM dataTerm
  rw [←List.mapM_map,List.attach_map_subtype_val]

private theorem read_str (s : String) : dataTerm (str s) = some (toTerm (.sym (labelCode s))) := by
  simp [str,dataTerm,toTerm,RootRewritesOnTheStep.symTerm]

private theorem read_nat (n : Nat) : dataTerm (nat n) = some (toTerm (numeral n)) := by
  induction n with
  | zero => simp [nat,dataTerm,numeral,toTerm,RootRewritesOnTheStep.symTerm]
  | succ n ih => simp only [nat,read_form,List.mapM_cons,List.mapM_nil,ih]; rfl

private theorem read_opt (d : Option String) : dataTerm (opt d) = some (toTerm (optionRow d)) := by
  cases d with
  | none => simp [opt,dataTerm,optionRow,toTerm,RootRewritesOnTheStep.symTerm]
  | some s => simp only [opt,read_form,List.mapM_cons,List.mapM_nil,read_str]; rfl

private theorem read_names (ds : List String) : dataTerm (cells (ds.map str)) = some (toTerm (namesRow ds)) := by
  induction ds with
  | nil => change dataTerm (.symbol "nil") = _; simp [dataTerm,namesRow,toTerm,RootRewritesOnTheStep.symTerm]
  | cons s ds ih =>
    change dataTerm (form "cell" [str s,cells (ds.map str)]) = _
    simp only [read_form,List.mapM_cons,List.mapM_nil,read_str,ih]; rfl

private theorem read_kind (k : CollType) :
    dataTerm (collection k) = some (toTerm (.sym (collectionCode k))) := by
  cases k <;> simp [collection,dataTerm,collectionCode,toTerm,RootRewritesOnTheStep.symTerm]

mutual
  theorem raw_read : ∀ t : Pattern, dataTerm (raw t) = some (toTerm (encode t))
    | .fvar _ => by simp only [raw,read_form,List.mapM_cons,List.mapM_nil,read_str]; rfl
    | .bvar _ => by simp only [raw,read_form,List.mapM_cons,List.mapM_nil,read_nat]; rfl
    | .apply _ xs => by simp only [raw,read_form,List.mapM_cons,List.mapM_nil,read_str,args_read xs]; rfl
    | .lambda _ b => by simp only [raw,read_form,List.mapM_cons,List.mapM_nil,read_opt,raw_read b]; rfl
    | .multiLambda _ _ b => by simp only [raw,read_form,List.mapM_cons,List.mapM_nil,read_nat,read_names,raw_read b]; rfl
    | .subst b x => by simp only [raw,read_form,List.mapM_cons,List.mapM_nil,raw_read b,raw_read x]; rfl
    | .collection _ xs _ => by simp only [raw,read_form,List.mapM_cons,List.mapM_nil,read_kind,args_read xs,read_opt]; rfl
  theorem args_read : ∀ xs : List Pattern, dataTerm (args xs) = some (toTerm (encodeList xs))
    | [] => by simp [args,dataTerm,encodeList,toTerm,RootRewritesOnTheStep.symTerm]
    | x :: xs => by simp only [args,read_form,List.mapM_cons,List.mapM_nil,raw_read x,args_read xs]; rfl
end

theorem raw_injective : Function.Injective raw := by
  intro t u eq
  have got := Option.some.inj (by simpa only [raw_read] using congrArg dataTerm eq)
  apply RootRewritesOnTheStep.encode_injective
  simpa only [inst_toTerm] using congrArg (inst (fun _ => Expr.sym 0)) got

theorem public_eq_iff (t u : Pattern) : publicObject t = publicObject u ↔ t.eraseBinderMetadata = u.eraseBinderMetadata :=
  raw_injective.eq_iff

open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)

@[simp] theorem ground_form (h : String) (xs : List Atom) : isGroundAtom (form h xs) = xs.all isGroundAtom := by
  change isGroundAtom.isGroundList xs = _
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [isGroundAtom.isGroundList,List.all_cons,ih]

@[simp] theorem ground_str (s : String) : isGroundAtom (str s) = true := rfl
@[simp] theorem ground_symbol (s : String) : isGroundAtom (.symbol s) = true := rfl
@[simp] theorem ground_nat (n : Nat) : isGroundAtom (nat n) = true := by
  induction n with | zero => rfl | succ n ih => simp [nat,ih]

@[simp] theorem ground_opt (d : Option String) : isGroundAtom (opt d) = true := by cases d <;> simp [opt]
@[simp] theorem ground_kind (k : CollType) : isGroundAtom (collection k) = true := by cases k <;> rfl
@[simp] theorem ground_cells (xs : List Atom) : isGroundAtom (cells xs) = xs.all isGroundAtom := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change isGroundAtom (form "cell" [x,cells xs]) = _; simp [ih]

mutual
  @[simp] theorem ground_raw : ∀ t : Pattern, isGroundAtom (raw t) = true
    | .fvar _ => by simp [raw]
    | .bvar _ => by simp [raw]
    | .apply _ xs => by simp [raw,ground_args xs]
    | .lambda _ b => by simp [raw,ground_raw b]
    | .multiLambda _ _ b => by simp [raw,ground_raw b]
    | .subst b x => by simp [raw,ground_raw b,ground_raw x]
    | .collection _ xs _ => by simp [raw,ground_args xs]
  @[simp] theorem ground_args : ∀ xs : List Pattern, isGroundAtom (args xs) = true
    | [] => rfl
    | x :: xs => by simp [args,ground_raw x,ground_args xs]
end

@[simp] theorem ground_public (t : Pattern) : isGroundAtom (publicObject t) = true := ground_raw _

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Payload
