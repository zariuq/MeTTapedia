module

public import Mettapedia.GSLT.LanguageDef.TypedGraphDecoding.MM2TypedNativeWire

@[expose] public section

def main (args : List String) : IO Unit :=
  match args with
  | [path] =>
      Mettapedia.GSLT.LanguageDef.TypedGraphDecoding.MM2TypedNativeWire.writeWire path
  | _ => throw <| IO.userError "usage: ExportMM2TypedNative OUTPUT"

end
