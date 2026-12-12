module

public import Mettapedia.OSLF.MeTTaIL.Export
public import Mettapedia.Languages.MinskyLite.LanguageDef


@[expose] public section

open Mettapedia.OSLF.MeTTaIL.Export
open Mettapedia.Languages.MinskyLite.LanguageDef

/-- Print MinskyLite as Rust `language!` macro text to stdout. -/
def main (_args : List String) : IO UInt32 := do
  IO.println (renderLanguageWithUserSyntax minskyLite)
  pure 0
