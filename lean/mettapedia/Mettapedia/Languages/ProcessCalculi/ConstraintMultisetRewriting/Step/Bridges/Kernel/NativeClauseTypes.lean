import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Kernel.NativeClauseSymbols

/-! Expected typed syntax of the native record case theorem. This data grants no admission: the complete table must pass NativeClauseReadback against the received cache. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeClauseData

open Mettapedia.Logic Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.HOLLight
open NativeClauseReadback

/- Each row declares the source type, its HOL representation, and the translation law. -/

open Lean Elab Command

declare_syntax_cat nativeClauseTypeRow
syntax num ":=" "operation " ident "[" num,* "]" : nativeClauseTypeRow
syntax num ":=" "boolean" : nativeClauseTypeRow
syntax num ":=" "arrow " num num : nativeClauseTypeRow

syntax (name := nativeClauseTypes) "declare_native_clause_types " "[" nativeClauseTypeRow,* "]" : command

private def clauseTypeName (site : Syntax) (stem : String) (index : Nat)
    (suffix := "") : Ident :=
  mkIdentFrom site (Lean.Name.mkSimple (stem ++ toString index ++ suffix))

private theorem clauseArrowMeaning (sourceLeft sourceRight : Ty)
    (left right : HOL.Ty AtomicTy)
    (leftMeaning : sourceLeft.toHOL = left) (rightMeaning : sourceRight.toHOL = right) :
    (Ty.function sourceLeft sourceRight).toHOL = .arr left right :=
  (Ty.toHOL_function sourceLeft sourceRight).trans (congrArg₂ HOL.Ty.arr leftMeaning rightMeaning)

private def declareClauseRow (row : TSyntax `nativeClauseTypeRow) (index : Nat) : CommandElabM Unit :=
  withRef row do
    let source := clauseTypeName row "t" index
    let target := clauseTypeName row "h" index
    let meaning := clauseTypeName row "t" index "_meaning"
    let raw := mkIdentFrom row `_ops
    let ops := mkIdentFrom row `ops
    match row with
    | `(nativeClauseTypeRow| $declared:num := operation $field:ident [$indices:num,*]) =>
        unless declared.getNat == index && indices.getElems.all (fun i => i.getNat < index) do
          throwError "An operation row must cite earlier types at its declared address"
        let children ← indices.getElems.mapM fun (i : TSyntax `num) => do
          let child := clauseTypeName i "t" i.getNat
          `($child $raw)
        let opProjection := mkIdentFrom field (`Operations ++ field.getId)
        elabCommand (← `(def $source ($raw : Operations) : Ty := Ty.op ($opProjection $raw) [$children,*]))
        elabCommand (← `(def $target ($ops : Operations) : HOL.Ty AtomicTy := ($source $ops).toHOL))
        elabCommand (← `(theorem $meaning ($ops : Operations) : ($source $ops).toHOL = $target $ops := rfl))
    | `(nativeClauseTypeRow| $declared:num := boolean) =>
        unless declared.getNat == index do throwError "Wrong address for boolean row"
        elabCommand (← `(def $source ($raw : Operations) : Ty := Ty.bool))
        elabCommand (← `(def $target ($raw : Operations) : HOL.Ty AtomicTy := .prop))
        elabCommand (← `(theorem $meaning ($ops : Operations) : ($source $ops).toHOL = $target $ops :=
          Ty.toHOL_bool))
    | `(nativeClauseTypeRow| $declared:num := arrow $left:num $right:num) =>
        unless declared.getNat == index && left.getNat < index && right.getNat < index do
          throwError "An arrow row must cite earlier types at its declared address"
        let tl := clauseTypeName left "t" left.getNat
        let tr := clauseTypeName right "t" right.getNat
        let hl := clauseTypeName left "h" left.getNat
        let hr := clauseTypeName right "h" right.getNat
        let ml := clauseTypeName left "t" left.getNat "_meaning"
        let mr := clauseTypeName right "t" right.getNat "_meaning"
        elabCommand (← `(def $source ($raw : Operations) : Ty := Ty.function ($tl $raw) ($tr $raw)))
        elabCommand (← `(def $target ($ops : Operations) : HOL.Ty AtomicTy := .arr ($hl $ops) ($hr $ops)))
        elabCommand (← `(theorem $meaning ($ops : Operations) : ($source $ops).toHOL = $target $ops :=
          clauseArrowMeaning ($tl $ops) ($tr $ops) ($hl $ops) ($hr $ops) ($ml $ops) ($mr $ops)))
    | _ => throwUnsupportedSyntax

elab_rules : command
  | `(command| declare_native_clause_types [$rows:nativeClauseTypeRow,*]) => do
      for (row, index) in rows.getElems.zipIdx do
        declareClauseRow row index

declare_native_clause_types [
  0 := operation o0 [],
  1 := operation o1 [0],
  2 := operation o2 [],
  3 := operation o1 [2],
  4 := operation o1 [3],
  5 := operation o3 [],
  6 := operation o4 [5, 5],
  7 := operation o4 [5, 6],
  8 := operation o1 [7],
  9 := operation o4 [5, 7],
  10 := operation o4 [5, 9],
  11 := operation o1 [10],
  12 := operation o1 [6],
  13 := operation o1 [5],
  14 := operation o4 [12, 5],
  15 := operation o4 [13, 14],
  16 := operation o4 [13, 15],
  17 := operation o4 [12, 16],
  18 := operation o4 [8, 17],
  19 := operation o4 [11, 18],
  20 := operation o4 [8, 19],
  21 := operation o4 [4, 20],
  22 := operation o4 [1, 21],
  23 := operation o5 [],
  24 := boolean,
  25 := arrow 22 24,
  26 := arrow 23 25,
  27 := arrow 22 26,
  28 := arrow 24 24,
  29 := arrow 24 28,
  30 := arrow 1 24,
  31 := arrow 30 24,
  32 := arrow 4 24,
  33 := arrow 32 24,
  34 := arrow 8 24,
  35 := arrow 34 24,
  36 := arrow 11 24,
  37 := arrow 36 24,
  38 := arrow 12 24,
  39 := arrow 38 24,
  40 := arrow 13 24,
  41 := arrow 40 24,
  42 := arrow 5 24,
  43 := arrow 42 24,
  44 := arrow 21 22,
  45 := arrow 1 44,
  46 := arrow 20 21,
  47 := arrow 4 46,
  48 := arrow 19 20,
  49 := arrow 8 48,
  50 := arrow 18 19,
  51 := arrow 11 50,
  52 := arrow 17 18,
  53 := arrow 8 52,
  54 := arrow 16 17,
  55 := arrow 12 54,
  56 := arrow 15 16,
  57 := arrow 13 56,
  58 := arrow 14 15,
  59 := arrow 13 58,
  60 := arrow 5 14,
  61 := arrow 12 60,
  62 := arrow 13 23,
  63 := arrow 4 4,
  64 := arrow 4 63,
  65 := arrow 13 13,
  66 := arrow 13 65,
  67 := arrow 5 65,
  68 := arrow 5 42,
  69 := arrow 4 5,
  70 := arrow 4 3,
  71 := arrow 5 70,
  72 := arrow 13 3,
  73 := arrow 4 32,
  74 := arrow 5 23,
  75 := arrow 8 8,
  76 := arrow 8 75,
  77 := arrow 13 5,
  78 := arrow 8 34,
  79 := arrow 4 78,
  80 := arrow 1 79,
  81 := arrow 8 78,
  82 := arrow 8 81,
  83 := arrow 4 82,
  84 := operation o6 [],
  85 := arrow 84 24,
  86 := arrow 5 85,
  87 := arrow 8 86,
  88 := arrow 4 87,
  89 := arrow 3 84,
  90 := arrow 5 77,
  91 := operation o1 [84],
  92 := arrow 91 24,
  93 := arrow 92 24,
  94 := arrow 5 62,
  95 := arrow 23 24,
  96 := arrow 22 95,
  97 := operation o4 [3, 5],
  98 := operation o1 [97],
  99 := operation o7 [5],
  100 := arrow 3 99,
  101 := arrow 98 100,
  102 := arrow 1 98,
  103 := arrow 5 99,
  104 := arrow 13 92,
  105 := arrow 86 104,
  106 := arrow 91 84,
  107 := arrow 3 106,
  108 := arrow 85 24,
  109 := arrow 5 74,
  110 := arrow 11 11,
  111 := arrow 11 110,
  112 := arrow 10 110,
  113 := arrow 9 10,
  114 := arrow 5 113,
  115 := arrow 5 5,
  116 := arrow 7 9,
  117 := arrow 5 116,
  118 := arrow 6 7,
  119 := arrow 5 118,
  120 := arrow 5 6,
  121 := arrow 5 120,
  122 := operation o8 [],
  123 := arrow 122 24,
  124 := arrow 5 123,
  125 := arrow 8 124,
  126 := arrow 8 125,
  127 := arrow 4 126,
  128 := arrow 84 122,
  129 := arrow 3 128,
  130 := operation o4 [84, 84],
  131 := operation o1 [130],
  132 := arrow 131 24,
  133 := arrow 132 24,
  134 := operation o4 [3, 84],
  135 := operation o1 [134],
  136 := operation o7 [84],
  137 := arrow 3 136,
  138 := arrow 135 137,
  139 := arrow 1 135,
  140 := arrow 84 136,
  141 := arrow 84 84,
  142 := arrow 131 141,
  143 := operation o9 [],
  144 := arrow 143 24,
  145 := arrow 144 24,
  146 := arrow 5 144,
  147 := arrow 11 146,
  148 := arrow 8 147,
  149 := arrow 4 148,
  150 := arrow 143 84,
  151 := arrow 84 141,
  152 := arrow 122 122,
  153 := arrow 122 152,
  154 := arrow 143 122,
  155 := arrow 3 24,
  156 := arrow 155 24,
  157 := arrow 84 143,
  158 := arrow 3 157,
  159 := arrow 84 152,
  160 := arrow 5 152,
  161 := arrow 134 160,
  162 := arrow 84 134,
  163 := arrow 3 162,
  164 := arrow 12 12,
  165 := arrow 12 164,
  166 := arrow 6 164,
  167 := operation o1 [122],
  168 := arrow 167 24,
  169 := arrow 5 168,
  170 := arrow 8 169,
  171 := arrow 8 170,
  172 := arrow 4 171,
  173 := arrow 143 143,
  174 := arrow 143 173,
  175 := arrow 168 24,
  176 := arrow 123 24,
  177 := arrow 6 5,
  178 := arrow 12 6,
  179 := arrow 5 178,
  180 := arrow 3 3,
  181 := arrow 2 180,
  182 := arrow 24 2,
  183 := arrow 24 182,
  184 := arrow 24 183,
  185 := arrow 24 184,
  186 := arrow 24 185,
  187 := arrow 24 186,
  188 := arrow 24 187,
  189 := arrow 24 188,
  190 := arrow 122 168,
  191 := arrow 122 123,
  192 := arrow 12 74,
  193 := arrow 130 24,
  194 := arrow 6 193,
  195 := arrow 12 132,
  196 := arrow 194 195,
  197 := arrow 130 84,
  198 := arrow 131 152,
  199 := operation o4 [143, 143],
  200 := operation o1 [199],
  201 := arrow 200 24,
  202 := arrow 201 24,
  203 := arrow 199 24,
  204 := arrow 6 203,
  205 := arrow 12 201,
  206 := arrow 204 205,
  207 := arrow 199 143,
  208 := arrow 199 201,
  209 := arrow 143 199,
  210 := arrow 143 209,
  211 := operation o4 [122, 122],
  212 := operation o1 [211],
  213 := arrow 212 152,
  214 := arrow 199 211,
  215 := arrow 200 212,
  216 := arrow 214 215,
  217 := arrow 214 24,
  218 := arrow 217 214,
  219 := arrow 211 24,
  220 := arrow 211 219,
  221 := arrow 122 211,
  222 := arrow 122 221,
  223 := operation o1 [143],
  224 := arrow 223 24,
  225 := arrow 224 24,
  226 := arrow 13 74,
  227 := arrow 5 226,
  228 := arrow 13 224,
  229 := arrow 146 228,
  230 := arrow 144 224,
  231 := arrow 223 167,
  232 := arrow 154 231,
  233 := arrow 5 115,
  234 := arrow 1 1,
  235 := arrow 0 234,
  236 := arrow 5 0,
  237 := arrow 3 236,
  238 := arrow 84 0,
  239 := arrow 3 238,
  240 := arrow 143 0,
  241 := arrow 1 144,
  242 := arrow 5 241,
  243 := operation o4 [3, 143],
  244 := operation o1 [243],
  245 := arrow 244 240,
  246 := arrow 244 244,
  247 := arrow 243 246,
  248 := arrow 143 243,
  249 := arrow 3 248,
  250 := arrow 3 32,
  251 := arrow 143 4,
  252 := arrow 84 4,
  253 := arrow 5 109,
  254 := arrow 5 253,
  255 := arrow 3 0,
  256 := arrow 3 255,
  257 := arrow 143 256,
  258 := arrow 3 257,
  259 := arrow 4 143,
  260 := arrow 143 259,
  261 := arrow 3 260,
  262 := arrow 3 261,
  263 := arrow 3 262,
  264 := arrow 143 260,
  265 := arrow 3 264,
  266 := arrow 3 265,
  267 := arrow 3 266
]

def signature (ops : Operations) : Signature := {
  state := h22 ops
  record := h23 ops
  step := (.const (.constant ops.c0 (t27 ops) (t27_meaning ops)))
  disjunction := (.const (.constant ops.c1 (t29 ops) (t29_meaning ops)))
}

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeClauseData
