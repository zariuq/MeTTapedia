module

public import Mettapedia.GSLT.Compilation.EvaluationSourceTraversal

/-! # Declaration keys used by the evaluator emitter

The tag before the first underscore identifies a control family. A frame's
decimal suffix identifies its stage; a contraction's decimal prefix identifies
its source-rule occurrence, even if a guest label or sort contains underscores.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
namespace DeclarationKeys
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (Spec)
open SourceInventory (slots)

private theorem before_sep (a b : String) (free : '_' ∉ a.toList) :
    (a ++ "_" ++ b).toList.takeWhile (fun c => c != '_') = a.toList := by
  have good : ∀ c ∈ a.toList, (c != '_') = true := by
    intro c hx
    apply bne_iff_ne.mpr
    rintro rfl; exact free hx
  simp [String.toList_append,List.append_assoc,List.takeWhile_append_of_pos good]

theorem separated {a b x y : String} (first : '_' ∉ a.toList) (second : '_' ∉ b.toList)
    (eq : a ++ "_" ++ x = b ++ "_" ++ y) : a = b ∧ x = y := by
  have read := congrArg (fun s : String => s.toList.takeWhile (fun c => c != '_')) eq
  have e : a = b := String.toList_inj.mp ((before_sep a x first).symm.trans (read.trans (before_sep b y second)))
  subst b
  exact ⟨rfl,(String.append_right_inj _).mp eq⟩

inductive Tag
  | eval | apply | reduce | done | halt | kont
  | value | ready | focus | resume | returning | contract | frame
  deriving DecidableEq

def Tag.text : Tag → String
  | .eval => "Eval" | .apply => "Apply" | .reduce => "Reduce" | .done => "Done" | .halt => "Halt" | .kont => "Kont"
  | .value => "Value" | .ready => "Ready" | .focus => "Focus" | .resume => "Resume"
  | .returning => "Return" | .contract => "Contract" | .frame => "Frame"

private theorem tag_unique {r s : Tag} : r.text = s.text → r = s := by cases r <;> cases s <;> decide
private theorem tag_clean (r : Tag) : '_' ∉ r.text.toList := by cases r <;> decide

def name (n : Layout) (tag : Tag) (payload : String) := n.stem ++ tag.text ++ "_" ++ payload

theorem name_inj {n : Layout} {r s : Tag} {a b : String} (eq : name n r a = name n s b) : r = s ∧ a = b := by
  have same := (String.append_right_inj n.stem).mp (show n.stem ++ (r.text ++ "_" ++ a) = n.stem ++ (s.text ++ "_" ++ b) by
    simpa only [name,String.append_assoc] using eq)
  have both := separated (tag_clean r) (tag_clean s) same
  exact ⟨tag_unique both.1,both.2⟩

def staged (g : String) (j : Nat) := g ++ "_" ++ toString j
def contracted (i : Nat) (sort : String) := toString i ++ "_" ++ sort

theorem staged_inj {g h : String} {i j : Nat} (eq : staged g i = staged h j) : g = h ∧ i = j := by
  apply SourceInventory.frame_injective ({stem := ""} : Layout)
  simpa only [Layout.frame,staged,String.append_assoc] using congrArg (fun x => "" ++ "Frame_" ++ x) eq

theorem contracted_inj {i j : Nat} {s t : String} (eq : contracted i s = contracted j t) : i = j ∧ s = t := by
  have clean (k : Nat) : '_' ∉ (toString k).toList := by
    change '_' ∉ k.repr.toList
    simp
  have parts := separated (clean i) (clean j) eq
  exact ⟨Nat.repr_injective parts.1,parts.2⟩

inductive RuleKey
  | value (head : String) | ready (head : String) | focus (head : String) | resume (head : String) (stage : Nat)
  | returning (sort : String) | contract (i : Nat) (sort : String)
  deriving DecidableEq

def RuleKey.data : RuleKey → Tag × String
  | .value h => (.value,h) | .ready h => (.ready,h) | .focus h => (.focus,h)
  | .resume h j => (.resume,staged h j) | .returning s => (.returning,s) | .contract i s => (.contract,contracted i s)

def RuleKey.text (n : Layout) (k : RuleKey) := name n k.data.1 k.data.2

theorem RuleKey.text_injective (n : Layout) : Function.Injective (RuleKey.text n) := by
  intro a b eq
  obtain ⟨tags,payload⟩ := name_inj eq
  cases a <;> cases b <;> simp only [RuleKey.data] at tags payload <;> cases tags
  all_goals first
    | exact congrArg RuleKey.value payload
    | exact congrArg RuleKey.ready payload
    | exact congrArg RuleKey.focus payload
    | exact congrArg RuleKey.returning payload
    | exact congrArg₂ RuleKey.resume (staged_inj payload).1 (staged_inj payload).2
    | exact congrArg₂ RuleKey.contract (contracted_inj payload).1 (contracted_inj payload).2

def front (s : Spec) (g : GrammarRule) : RuleKey :=
  if g.label ∈ s.values then .value g.label else if (s.order g.label).isEmpty then .ready g.label else .focus g.label

def controlKeys (s : Spec) (g : GrammarRule) : List RuleKey :=
  front s g :: (if g.label ∈ s.values then [] else (List.range (s.order g.label).length).map (.resume g.label))

theorem map_stages {α β : Type} (ps : List α) (f : Nat → β) :
    ps.zipIdx.map (fun x => f x.2) = (List.range ps.length).map f := by
  change ps.zipIdx.map (f ∘ Prod.snd) = _
  rw [←List.map_map,List.zipIdx_map_snd,List.range_eq_range']

theorem numbered_controls (n : Layout) (s : Spec) (g : GrammarRule) :
    (controlRules n s g (slots s g)).map RewriteRule.name = (controlKeys s g).map (RuleKey.text n) := by
  by_cases val : g.label ∈ s.values
  · simp [controlRules,controlKeys,front,val,controlRule,RuleKey.text,RuleKey.data,name,Tag.text,String.append_assoc]
  · cases h : s.order g.label with
    | nil => simp [controlRules,slots,h,controlKeys,front,val,controlRule,RuleKey.text,RuleKey.data,name,Tag.text,String.append_assoc]
    | cons i rest =>
      let ps := (i :: rest).map (fun j => OperandSlot.mk j (SortedExecution.argumentSort g j))
      let suffix := fun (j : Nat) => n.stem ++ "Resume_" ++ g.label ++ "_" ++ toString j
      have actual : (controlRules n s g (slots s g)).map RewriteRule.name =
          (n.stem ++ "Focus_" ++ g.label) :: ps.zipIdx.map (fun p => suffix p.2) := by
        simp [ps,suffix,controlRules,slots,h,val,controlRule,List.map_map,Function.comp_def]
      rw [actual,map_stages ps suffix]
      simp [controlKeys,front,val,h,ps,suffix,RuleKey.text,RuleKey.data,name,Tag.text,staged,
        List.map_map,Function.comp_def,String.append_assoc]

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.DeclarationKeys
