"""Public boundaries for selecting rules via ordinary equation application."""
import argparse
import os
from pathlib import Path
import subprocess


def run(cmd,root,env):
    p = subprocess.run(cmd,cwd=root,env=env,capture_output=True,text=True,timeout=45,check=True)
    if p.stderr:
        raise ValueError(p.stderr)
    return p.stdout.splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta",required=True,type=Path)
    parser.add_argument("--provider",required=True,type=Path)
    parser.add_argument("--swi-petta",type=Path)
    args = parser.parse_args()
    binary, root = args.cetta.resolve(strict=True),args.provider.resolve(strict=True)
    files = Path(__file__).resolve().parent
    wanted=["(issued (rule hop (read (flag a)) (make (flag b))) ())",
            "(zero fuel-exhausted ())","(first-round fuel-exhausted (a a) (b))","(miss complete ())",
            "(joined complete (yes))","(edited complete (c) ())"]
    plain="((rule rec (read (flag a)) (make (result a))))"
    interpreted="((rule rec (read (interpreted a)) (make (result a))))"
    words = [f"(initial {plain} {plain})","true",f"(unrelated {plain})","true",
             f"(defined {interpreted} {plain})","true",f"(restored {plain})"]
    for lang in ["he","petta"]:
        for reference in ["0","1"]:
            env=dict(os.environ,CETTA_EXEC_SATURATION_REFERENCE=reference)
            lines=run([binary,"--lang",lang,"--profile","extended",files/"stored-rule-application.metta"],root,env)
            if lang=="he":
                if not all(l.startswith("[") and l.endswith("]") for l in lines):
                    raise ValueError(lines)
                lines=[l[1:-1] for l in lines]
            got=[l for l in lines if l not in ("true","()")]
            if got!=wanted:
                raise ValueError((lang,reference,got,wanted))
            print(f"{lang} saturation reference={reference}: issuance, zero fuel, duplicates, join and rule edit")
    engines = [("PeTTa/"+p,[binary,"--lang","petta"]+([] if p=="default" else ["--profile","extended"]))
               for p in ["default","extended"]]
    if args.swi_petta:
        engines.append(("SWI PeTTa",["bash",args.swi_petta.resolve(strict=True),"--silent"]))
    for label,cmd in engines:
        actual=run([*cmd,files/"petta-recipe-authority.metta"],root,os.environ.copy())
        if actual!=words:
            raise ValueError((label,actual,words))
        demand = run([*cmd,files/"petta-recipe-demand.metta"],root,os.environ.copy())
        expect = ["now-demanded","(mixed ((recipe-pair (println! must-stay-held) (strict value))))","true",
                  "(after-demand-edit ((recipe-pair true (strict value))))"]
        if demand != expect:
            raise ValueError((label,demand,expect))
        print(f"{label}: constructor definitions, quotation, and mixed demand before and after a type edit")


if __name__=="__main__":
    main()

