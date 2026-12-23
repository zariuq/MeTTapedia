module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.Generators
public import Mettapedia.GSLT.LanguageDef.ModuleSource.SortReadback

/-!
# What a written interpretation declares

The ordered tables have a single binding per source key. Each selected
operation uses the telescope of that source operation to elaborate its
body in the receiving presentation. No image is inferred from which
operators happen to occur in a particular query.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Control.OperatorTemplates (Rule)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open IndCompiler.Contextual
open LbnfDecode (Decode)
open SortReadback (bind_ok)
open DependentJudgments

variable {α : Type} {r : ModuleGrammar.Reader} {v w : Vertex} {x y : Program}
    {label : Atom} {h : Hop}

/-- A table and its entire source, including the order of its rows. -/
structure Table (tag : String) (read : Atom → Decode (String × α))
    (raw : Atom) (entries : List (String × α)) : Prop where
  keys : (entries.map Prod.fst).Nodup
  rows : ∃ xs, fields tag raw = .ok xs ∧ xs.mapM read = .ok entries

theorem Table.from_row {tag : String} {read : Atom → Decode (String × α)}
    {raw : Atom} {entries : List (String × α)} (tab : Table tag read raw entries)
    {entry : String × α} (member : entry ∈ entries) :
    ∃ xs a, fields tag raw = .ok xs ∧ a ∈ xs ∧ read a = .ok entry := by
  obtain ⟨xs,seen,mapped⟩ := tab.rows
  obtain ⟨a,atRow,ok⟩ := Mettapedia.Data.List.mapM_success_origin _ _ _ mapped entry member
  exact ⟨xs,a,seen,atRow,ok⟩

private theorem table {tag : String} {read : Atom → Decode (String × α)}
    {raw : Atom} {xs : List Atom} {items entries : List (String × α)}
    (seen : fields tag raw = .ok xs) (parsed : xs.mapM read = .ok items)
    (ok : unique items = .ok entries) : Table tag read raw entries := by
  unfold unique at ok
  split at ok
  · cases Except.ok.inj ok
    exact ⟨by assumption,_,seen,parsed⟩
  · contradiction

/-- All three tables and the unconsumed action fields come from the
same interpretation. Action admissibility is a further semantic check. -/
structure Source (reader : ModuleGrammar.Reader) (v w : Vertex) (x y : Program)
    (label : Atom) (h : Hop) : Prop where
  endpoints : h.before = v ∧ h.after = w ∧ h.label = label
  declarations : ∃ s o m, fields "interpret" label = .ok (s :: o :: m :: h.actions) ∧
    Table "sorts" (readSort x y) s h.sorts ∧
    Table "operators" (readOperator reader x y) o h.ops ∧
    Table "judgments" (readPort reader x y) m h.modes

theorem readHop_source (ok : readHop r v w x y label = .ok h) : Source r v w x y label h := by
  unfold readHop at ok
  obtain ⟨rows,seen,ok⟩ := bind_ok ok
  match rows with
  | s :: o :: m :: actions =>
    obtain ⟨_,ss,ok⟩ := bind_ok ok
    obtain ⟨_,st,ok⟩ := bind_ok ok
    obtain ⟨_,os,ok⟩ := bind_ok ok
    obtain ⟨_,ot,ok⟩ := bind_ok ok
    obtain ⟨_,ms,ok⟩ := bind_ok ok
    obtain ⟨_,mt,ok⟩ := bind_ok ok
    obtain ⟨_,su,ok⟩ := bind_ok ok
    obtain ⟨_,ou,ok⟩ := bind_ok ok
    obtain ⟨_,mu,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    exact ⟨⟨rfl,rfl,rfl⟩,s,o,m,seen,table ss st su,table os ot ou,table ms mt mu⟩
  | [] | [_] | [_,_] => contradiction

theorem Source.sort (src : Source r v w x y label h) {a b : String}
    (mem : (a,b) ∈ h.sorts) :
    (types x.root.entry a).isSome ∧ (types y.root.entry b).isSome := by
  obtain ⟨_,_,_,_,tab,_⟩ := src.declarations
  obtain ⟨_,row,_,_,ok⟩ := tab.from_row mem
  unfold readSort at ok
  split at ok
  · split at ok
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
      exact Bool.and_eq_true_iff.mp (by assumption)
    · contradiction
  · contradiction

theorem Source.operation (src : Source r v w x y label h) {a : String} {op : Rule}
    (mem : (a,op) ∈ h.ops) :
    ∃ d body, ConstructorNames.lookup x.root.entry.view .operation (Pattern.literalHead a) = some d ∧
      templates r y d.source.fields a body = .ok op := by
  obtain ⟨_,_,_,_,_,tab,_⟩ := src.declarations
  obtain ⟨_,row,_,_,ok⟩ := tab.from_row mem
  unfold readOperator at ok
  split at ok
  · split at ok
    · obtain ⟨_,template,eq⟩ := bind_ok ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
      exact ⟨_,_,by assumption,template⟩
    · contradiction
  · contradiction

theorem Source.ports (src : Source r v w x y label h) {a : String} {p : PortImage}
    (mem : (a,p) ∈ h.modes) :
    ∃ s t, x.root.judgments.find? (·.header.name == a) = some s ∧
      y.root.judgments.find? (·.header.name == p.name) = some t ∧
      p.arity = s.count ∧ match p.terms with
        | none => s.count = t.count
        | some ops => s.header.observation = .ordinary ∧ t.header.observation = .ordinary ∧
          ops.length = t.count ∧
          ∃ args : List Atom, args.mapM (templates r y ((List.range s.count).map (fun i => s!"port{i}")) a)
            = .ok ops := by
  obtain ⟨_,_,_,_,_,_,tab⟩ := src.declarations
  obtain ⟨_,row,_,_,ok⟩ := tab.from_row mem
  unfold readPort at ok
  split at ok
  · split at ok
    · rename_i s hs
      split at ok
      · rename_i t ht
        split at ok
        · split at ok
          · rename_i counts
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
            exact ⟨s,t,hs,ht,rfl,eq_of_beq counts⟩
          · contradiction
        · split at ok
          · split at ok
            · rename_i ordinary
              obtain ⟨args,_,ok⟩ := bind_ok ok
              split at ok
              · rename_i n
                obtain ⟨ops,mapped,ok⟩ := bind_ok ok
                obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
                obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ordinary
                have length := (Mettapedia.Data.List.mapM_success_forall₂ _ _ _ mapped).length_eq
                exact ⟨s,t,hs,ht,rfl,eq_of_beq one,eq_of_beq two,
                  length.symm.trans (eq_of_beq n),args,mapped⟩
              · contradiction
            · contradiction
          · contradiction
      · contradiction
    · contradiction
  · contradiction

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
