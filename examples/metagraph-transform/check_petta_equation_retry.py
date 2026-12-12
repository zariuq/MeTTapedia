"""Original suspended declaration versus live interpretation of its body.

The retained-occurrence comparison is a pass/fail conformance gate. With
--require-swi the second comparison also fails on a semantic difference;
a different pending classification is never silently treated as agreement.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
from check_petta_application_origins import audit,require


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--provider",type=Path,required=True)
    parser.add_argument("--build",type=Path,required=True)
    parser.add_argument("--swi-petta",type=Path,required=True)
    parser.add_argument("--require-swi",action="store_true")
    args=parser.parse_args()
    here=Path(__file__).resolve().parent
    expected=json.loads((here/"petta-retained-recipe.expected.json").read_text())
    require([r["edit"] for r in expected]==[3,5,3,5],"expected resumption across the nested edit")
    def run(cmd,file,env):
        return subprocess.run([*cmd,here/file],cwd=args.provider,capture_output=True,text=True,timeout=40,check=True,env=env)
    names=["petta-retained-recipe.metta","petta-retry-body-demand.metta","petta-retry-demand-order.metta"]
    shell=["bash",args.swi_petta.resolve(strict=True),"--silent"]
    source=[run(shell,file,os.environ.copy()) for file in names]
    require(all(not p.stderr for p in source),[p.stderr for p in source])
    require(source[0].stdout.splitlines()[-2:]==["(edited-run ((after nested) retained))","(fresh-run (editor replacement))"],"wrong retained control")
    build=args.build.resolve(strict=True)
    # P-DEF-4 / DIFF-22 is an intentional profile contract. Test both
    # positive results, not merely the fact that the two hosts disagree.
    fixed=[
        "(before-edit (changed (active a)))\n(fresh (editor (active a)))\n",
        "consuming-first\nentered-second\nentered-second\n(observed (changed (pair (found) (active a))))\n(fresh (editor (pair (found) (active a))))\n",
    ]
    translated=[s.replace("(active a)", "(flag a)", 1) for s in fixed]
    require([p.stdout for p in source[1:]]==translated,("translated-clause reference",source))
    wrong=[]
    for profile in ["default","extended"]:
        for route in ["compiled","search"]:
            flags=["--lang","petta"]+([] if profile=="default" else ["--profile","extended"])
            env=os.environ.copy()
            env.pop("CETTA_OPEN_EQUATIONS_REFERENCE",None)
            if route=="search": env["CETTA_OPEN_EQUATIONS_REFERENCE"]="1"
            for n,file in enumerate(names):
                ctl=run([build/"control",*flags],file,env)
                require(not ctl.stderr,ctl.stderr)
                if n==0:
                    measured=run([build/"observer",*flags],file,env)
                    require(measured.stdout==ctl.stdout==source[0].stdout,"incorrect retry value or observer side effect")
                    audit(measured.stderr,expected,route)
                else:
                    require(ctl.stdout==fixed[n-1],("reached-program policy",profile,route,ctl.stdout))
                    if n==2:
                        for p in [source[n],ctl]:
                            lines=p.stdout.splitlines()
                            require(lines[:3]==["consuming-first","entered-second","entered-second"] and
                                    "(pair (found)" in lines[3] and "(pair (found)" in lines[4],
                                    ("unexpected effect order or space visibility",lines))
                    if ctl.stdout!=source[n].stdout:
                        wrong.append((profile,route,file))
            print(f"{profile}/{route}: suspended origin and new entry agree; actual body comparison performed")
    if wrong:
        print(f"P-DEF-4 / DIFF-22: both specified outcomes verified in {len(wrong)} pending-body comparisons.")
    else:
        print("all pending-body results agree with the SWI reference")
    if args.require_swi and wrong:
        print("Exact-SWI comparison differs as documented; this is not a failure of the CeTTa profile contract.")
        raise SystemExit(1)


if __name__=="__main__":
    main()

