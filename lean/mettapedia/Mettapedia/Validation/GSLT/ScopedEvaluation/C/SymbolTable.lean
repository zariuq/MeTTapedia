module

public import Mettapedia.Validation.GSLT.ScopedEvaluation.C.DriverSyntax

/-! # Symbol table for an emitted RuleC unit

The compiled operands refer to the macros in the emitted header. Recover
their meanings from the actual constructor inventory and ordered symbol
initialization. Neither meaning depends on how the C name was mangled.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.RuleC

open Mettapedia.GSLT.LanguageDef.NativeOps.NativeC
open PrivateCalls.RuleC.DriverSyntax (Definition)

def lexText (text : String) : Except String (List Token) :=
  (lex text.toList).mapError fun _ => "invalid token in the RuleC name inventory"

def uint (spelling : Name) (bits : Nat) : Except String Nat := do
  let some number := unsignedChars? spelling | throw "invalid unsigned RuleC name ordinal"
  if number < 2 ^ bits then return number else throw "RuleC name ordinal exceeds its physical width"

structure Macros where
  symbols : List (Name × Nat) := []
  tags : List (Name × Nat) := []

def readMacros : List Token → Except String (Macros × List Token)
  | .punctuation ['#'] :: .identifier ['d','e','f','i','n','e'] :: .identifier name ::
      .identifier ['T','B','_','S','Y','M'] :: .punctuation ['('] :: .number raw ::
      .punctuation [')'] :: rest => do
    let value ← uint raw 29
    let (later,after) ← readMacros rest
    return ({later with symbols := (name,value) :: later.symbols},after)
  | .punctuation ['#'] :: .identifier ['d','e','f','i','n','e'] :: .identifier name ::
      .punctuation ['('] :: .punctuation ['('] :: .identifier ['u','i','n','t','1','6','_','t'] ::
      .punctuation [')'] :: .number raw :: .punctuation [')'] :: rest => do
    let value ← uint raw 16
    unless 1 < value && value < 65532 do throw "constructor macro reuses a reserved native tag"
    let (later,after) ← readMacros rest
    return ({later with tags := (name,value) :: later.tags},after)
  | rest => pure ({},rest)

structure Constructor where
  macroName : Name
  label : String
  arity : Nat
  tag : Nat
  deriving DecidableEq, Repr

def entries (tags : List (Name × Nat)) : List Token → Except String (List Constructor × List Token)
  | .punctuation ['{'] :: .quoted text :: .punctuation [','] :: .identifier name ::
      .punctuation [','] :: .number raw :: .punctuation ['}'] :: .punctuation [','] :: rest => do
    let some tag := tags.lookup name | throw "constructor has no defined native tag"
    let arity ← uint raw 8
    if arity = 0 then throw "a nullary constructor must use the symbol table"
    let (later,after) ← entries tags rest
    return (⟨name,String.ofList text,arity,tag⟩ :: later,after)
  | .punctuation ['{'] :: .identifier ['N','U','L','L'] :: .punctuation [','] :: .number ['0'] ::
      .punctuation [','] :: .number ['0'] :: .punctuation ['}'] :: .punctuation ['}'] ::
      .punctuation [';'] :: rest => pure ([],rest)
  | _ => throw "malformed RuleC constructor inventory"

def readHeader (stem header : String) : Except String (Macros × List Constructor) := do
  let all ← lexText header
  let .punctuation ['#'] :: .identifier ['i','f','n','d','e','f'] :: .identifier guardName ::
      .punctuation ['#'] :: .identifier ['d','e','f','i','n','e'] :: .identifier opened ::
      .punctuation ['#'] :: .identifier ['i','n','c','l','u','d','e'] :: .quoted _ :: tail := all
    | throw "expected the RuleC include guard and runtime header"
  unless opened == guardName do throw "mismatched RuleC include guard"
  let (macros,table) ← readMacros tail
  let names := macros.symbols.map Prod.fst ++ macros.tags.map Prod.fst
  unless names.Nodup && (macros.tags.map Prod.snd).Nodup do throw "duplicate RuleC macro or native tag"
  let start ← lexText s!"static inline const TbConstructor *{stem}_constructors(size_t *count) "
  let head ← lexText "{ static const TbConstructor entries[] = { "
  let beginning := start ++ head
  unless table.take beginning.length == beginning do throw "missing the generated constructor table"
  let (constructors,after) ← entries macros.tags (table.drop beginning.length)
  let ending ← lexText "*count = sizeof entries / sizeof *entries - 1; return entries; }"
  unless after.take ending.length == ending do throw "constructor enumeration changes its extent or selection"
  let endGuard ← lexText "#endif"
  let declarations := after.drop ending.length
  unless declarations.reverse.take endGuard.length == endGuard.reverse &&
      !(declarations.take (declarations.length - endGuard.length)).contains (.punctuation ['#']) do
    throw "an extra directive changes the generated name inventory"
  unless (constructors.map (·.macroName)).Perm (macros.tags.map Prod.fst) &&
      (constructors.map fun c => (c.label,c.arity)).Nodup do
    throw "the constructor table omits or repeats a native tag or label"
  return (macros,constructors)

def readSymbolCalls : List Token → Except String (List String)
  | [] => pure []
  | .punctuation ['('] :: .identifier ['v','o','i','d'] :: .punctuation [')'] ::
      .identifier ['t','b','_','s','y','m','_','i','n','t','e','r','n'] :: .punctuation ['('] ::
      .punctuation ['&'] :: .identifier ['c','t','x'] :: .punctuation ['-','>'] :: .identifier ['S'] ::
      .punctuation [','] :: .quoted text :: .punctuation [')'] :: .punctuation [';'] :: rest => do
    let later ← readSymbolCalls rest
    return String.ofList text :: later
  | _ => throw "unexpected operation in RuleC symbol initialization"

structure SymbolTable where
  symbols : List (Name × String)
  constructors : List Constructor
  deriving Repr

/-- The lambda tag has one field. Ordinary RuleC tags have the arity in
the installed inventory. Result tuples and scope records use other tags. -/
def SymbolTable.tagArity (names : SymbolTable) (tag : UInt16) : Option Nat :=
  if tag = 0 then some 1 else
    (names.constructors.find? (fun row => row.tag == tag.toNat)).map (·.arity)

def SymbolTable.Installed (names : SymbolTable) : Prop :=
  (names.constructors.map (·.tag)).Nodup ∧
    names.constructors.all (fun row => 1 < row.tag && row.tag < 65532) = true

instance (names : SymbolTable) : Decidable names.Installed := by
  unfold SymbolTable.Installed
  infer_instance

theorem SymbolTable.Installed.tag_range {names : SymbolTable} (installed : names.Installed)
    {row : Constructor} (present : row ∈ names.constructors) : 1 < row.tag ∧ row.tag < 65532 := by
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp installed.2 row present

theorem SymbolTable.Installed.tagArity {names : SymbolTable} (installed : names.Installed)
    {row : Constructor} (present : row ∈ names.constructors) :
    names.tagArity (UInt16.ofNat row.tag) = some row.arity := by
  obtain ⟨positive, bounded⟩ := installed.tag_range present
  have ordinal : (UInt16.ofNat row.tag).toNat = row.tag := by
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have different : UInt16.ofNat row.tag ≠ 0 := by
    intro zero
    rw [zero] at ordinal
    change 0 = row.tag at ordinal
    omega
  rw [SymbolTable.tagArity, ite_eq_right different, ordinal]
  cases found : names.constructors.find? (fun candidate => candidate.tag == row.tag) with
  | none =>
    have tested := List.find?_eq_none.mp found row present
    simp at tested
  | some other =>
    have member := List.mem_of_find?_eq_some found
    have same : other.tag = row.tag :=
      beq_iff_eq.mp (List.find?_some (p := fun candidate : Constructor => candidate.tag == row.tag) found)
    have unique := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ installed.1)).mp installed.1
    rw [unique other member row present same]
    rfl

theorem SymbolTable.tagArity_lambda (names : SymbolTable) : names.tagArity 0 = some 1 := by
  simp [SymbolTable.tagArity]

/-- Installed constructors use neither the variable tuple tag nor
the reserved range for scoped records. -/
theorem SymbolTable.Installed.tagArity_reserved {names : SymbolTable} (installed : names.Installed)
    {tag : UInt16} (reserved : tag = 1 ∨ 65532 ≤ tag.toNat) :
    names.tagArity tag = none := by
  have nonzero : tag ≠ 0 := by
    rintro rfl
    rcases reserved with low | high
    · exact (by decide : (0 : UInt16) ≠ 1) low
    · exact (by decide : ¬ 65532 ≤ (0 : UInt16).toNat) high
  rw [SymbolTable.tagArity,ite_eq_right nonzero]
  have absent : names.constructors.find? (fun row => row.tag == tag.toNat) = none := by
    apply List.find?_eq_none.mpr
    intro row present found
    have same := beq_iff_eq.mp found
    have range := installed.tag_range present
    rcases reserved with rfl | high
    · change row.tag = 1 at same
      omega
    · omega
  rw [absent]
  rfl

theorem SymbolTable.Installed.tagArity_tuple {names : SymbolTable} (installed : names.Installed) :
    names.tagArity 1 = none :=
  installed.tagArity_reserved (.inl rfl)

def readNames (stem header : String) (definitions : List Definition) : Except String SymbolTable := do
  let (macros,constructors) ← readHeader stem header
  let init ← Definition.lookup definitions (stem ++ "_init")
  let prepare ← lexText ("memset(ctx, 0, sizeof *ctx); tb_store_init(&ctx->S, init_ht_cap, " ++ stem ++ "_ap_canon);")
  unless init.body.take prepare.length == prepare do throw "RuleC begins symbol initialization in a different store"
  let installed ← readSymbolCalls (init.body.drop prepare.length)
  unless installed.Nodup && (macros.symbols.map Prod.snd).Perm (List.range installed.length) do
    throw "symbol macros and initialization do not assign exactly one name to each word"
  let symbols ← installed.zipIdx.mapM fun (name,id) => do
    let some (macroName,_) := macros.symbols.find? (fun (_,index) => index == id) |
      throw "installed symbol has no macro for its native ordinal"
    return (macroName,name)
  return ⟨symbols,constructors⟩

def SymbolTable.read (stem header : String) (definitions : List Definition) : Except String SymbolTable := do
  let names ← readNames stem header definitions
  if names.Installed then return names else throw "invalid installed constructor tags"

theorem SymbolTable.read_installed {stem header : String} {definitions : List Definition} {names : SymbolTable}
    (found : SymbolTable.read stem header definitions = .ok names) : names.Installed := by
  unfold SymbolTable.read at found
  cases checked : readNames stem header definitions with
  | error why => simp [checked, bind, Except.bind] at found
  | ok loaded =>
    simp only [checked, bind, Except.bind, pure, Except.pure, throw] at found
    split at found
    · cases Except.ok.inj found
      assumption
    · cases found

end Mettapedia.GSLT.Compilation.PrivateCalls.RuleC
