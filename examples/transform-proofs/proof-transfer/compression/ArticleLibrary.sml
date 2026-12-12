(* Read each query against the same immutable checked standard library.
   An ordinary article may import an axiom. Report its actual residual support. *)
local
  fun line f = let val i = TextIO.openIn f
      fun more () = case TextIO.inputLine i of NONE => []
        | SOME s => String.substring(s,0,size s - 1) :: more()
    in more() before TextIO.closeIn i end
  fun oneLine s = String.concatWith " " (String.tokens Char.isSpace s)
  val interpretation = Interpretation.fromTextFile {filename="library.int"}
  fun load (file,prior) = Article.union prior (Article.fromTextFile
    {savable=false, import=prior, interpretation=Interpretation.natural, filename=file})
  val library = List.foldl load Article.empty (line "library.txt")
  fun emit x = (print (x ^ "\n"); TextIO.flushOut TextIO.stdOut)
  fun fact s = (if Sequent.isStandardAxiom s then "foundation" else "external") ^
               "\t" ^ oneLine (Sequent.toString s)
  fun supply (seq,th) =
    let val assumptions = SequentSet.toList (Thm.axioms th)
    in if List.exists (fn s => Sequent.equal s seq) assumptions then emit "import\topen"
       else (emit ("import\tproved\t" ^ oneLine(Sequent.toString seq));
             List.app (fn s => emit ("uses\t" ^ fact s)) assumptions) end
  fun check file = let
    val article = Article.fromTextFile {savable=false, import=library, interpretation=interpretation, filename=file}
    val proof = case ThmSet.toList (Thms.thms (Article.thms article)) of [th] => th
               | _ => raise Fail "expected one exported root"
    in emit ("root\t" ^ oneLine(Thm.toString proof));
       List.app (fn s => emit ("requires\t" ^ fact s)) (SequentSet.toList(Thm.axioms proof)) end
  fun loop () = case TextIO.inputLine TextIO.stdIn of NONE => ()
    | SOME f => ((check (String.substring(f,0,size f-1)); emit "@ok")
        handle e => (emit (General.exnMessage e); emit "@error"); loop())
in
  val () = courseImportObserver := supply
  val () = emit "@ready"
  val () = loop()
end;
