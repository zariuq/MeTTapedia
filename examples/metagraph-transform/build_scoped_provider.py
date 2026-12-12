#!/usr/bin/env python3
"""Build a baseline and two isolated CLI candidates from already configured CeTTa objects."""
import argparse
import hashlib
import re
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
PINS = {
    "tcalc_core.c": "cf9bdbf888837ff7f6a02b748752bab82b769cd5ebb93a55e017560361393838",
    "tcalc_core.h": "82851cff9e1222bccbce97a44c89895ac342d9a0730a6ab33b8347b0498d9c09",
    "tcalc_core.export.c": "dbc6fdca406c23ab45a5b1e68dcffcdf771f886c1d66c15f60cf731abd2e87b4",
    "tcalc_space.c": "b8ca529c9bff0bfcf57b29f932d551aa7c7b699c4009c57b7064b5e3e8543a55",
    "tcalc_cli.c": "4552e86926de3104813bd894a94b5dd7e31d8e77ac67b4ec2027f6d1006cb47b",
    "tcalc_cli.h": "67df7c7633d34808f94aeeb36fbf4db62d48bd213d581dfa1de96d3ea8d94ca0",
}


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def ownership(source, out, cesta, coverage, make):
    """Run the real ownership exporter in a private module directory.

    The Cesta plan is not a whole-module Lean admission. A release must
    additionally supply the fresh certificate to the full generated gate.
    """
    top=out/"ownership"
    module=top/"native/tcalc"
    module.mkdir(parents=True)
    for name in ("src","include","lib","cesta","tools"):
        (top/name).symlink_to(source/name,target_is_directory=True)
    (top/"runtime").mkdir()
    (top/"native/kernel").symlink_to(source/"native/kernel",target_is_directory=True)
    tc=source/"native/tcalc"
    for f in tc.iterdir():
        if (f.is_dir() or f.suffix in (".c",".h",".inc",".module",".export",".plan",".data",".mk",".json")) and f.name not in (*PINS,"tcalc_core.cesta","tcalc_ownership_coverage.json"):
            (module/f.name).symlink_to(f,target_is_directory=f.is_dir())
    for name in PINS:
        shutil.copyfile(out/"split"/name,module/name)
    if digest(tc/"tcalc_core.cesta")!="dc58297535c0a6e71bfa3f5670e0eea81819ed0604bae32b7936d107c85990db":
        raise ValueError("ownership contract changed; rebase required")
    shutil.copyfile(tc/"tcalc_core.cesta",module/"tcalc_core.cesta")
    subprocess.run(["patch","--batch","--forward","--fuzz=0","-s","-p1","-i",HERE/"scoped-core-ownership.patch"],cwd=module,check=True)
    plan=top/"generated.plan"; exported=top/"generated.c"
    subprocess.run([cesta,"export-c","--std=c11","tcalc_core.cesta","-o",exported,"--plan",plan,"--","-I.","-D_POSIX_C_SOURCE=200809L"],cwd=module,check=True)
    if digest(exported)!=digest(out/"split/tcalc_core.export.c"):
        raise ValueError("ABI wrappers differ; this check alone does not compare the included C code")
    units = []
    for label,wrap,inc in (("source",tc/"tcalc_core.export.c",tc),
                           ("compiled",out/"split/tcalc_core.export.c",out/"split"),
                           ("exported",exported,module)):
        target=top/(label+".i")
        with target.open("wb") as stream:
            subprocess.run([*make,"open-cli-preprocess",f"OVERLAY={inc}",f"WRAPPER={wrap}"],
                           cwd=source,stdout=stream,check=True)
        units.append(digest(target))
    if units[0]==units[1] or units[1]!=units[2]:
        raise ValueError(f"source-sensitive translation unit comparison failed: {units}")
    print("Preprocessed C (baseline, compiled, exported):",*units,flush=True)
    data=plan.read_text()
    counts=[len(re.findall(r"^ \("+kind+r" ",data,re.M)) for kind in ("function","foreign","unchecked")]
    if not counts[0] or counts[2]: raise ValueError(f"incomplete ownership export: {counts}")
    print("Cesta export: functions/foreign/unchecked",*counts,"plan",digest(plan),flush=True)
    if coverage:
        shutil.copyfile(coverage.resolve(strict=True),module/"tcalc_ownership_coverage.json")
        subprocess.run(["make","--no-print-directory","-s","-f","native/tcalc/build.mk","check-tcalc-generated",
                        f"CESTA={cesta}"],cwd=top,check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("new_output", type=Path, help="a new build directory outside the provider source")
    parser.add_argument("--checked-batch", action="store_true", help="also build the checked CeTTa substrate and batch-ingress variant")
    parser.add_argument("--price-stages", action="store_true", help="also link each intermediate change for paired cost measurements")
    parser.add_argument("--postings", action="store_true", help="also test raw-ID bag postings; implies --checked-batch")
    parser.add_argument("--coverage",type=Path,help="fresh coverage record: also require the unmodified check-tcalc-generated")
    args = parser.parse_args()
    args.checked_batch |= args.postings
    source, out = args.source.resolve(strict=True), args.new_output.resolve()
    tc = source/"native/tcalc"
    for name, pin in PINS.items():
        if digest(tc/name) != pin:
            parser.error(f"{name} has changed; review and rebase this candidate before building")
    if out.is_relative_to(source) or source.is_relative_to(out):
        parser.error("output must be separate from the provider source")
    substrate = source/"src/space.c"
    # The second source adds set-specific firing effects in a separate
    # section. Each build fingerprints the actual baseline and linked objects.
    substrate_pins = {"ee9a27fdd90fb58a6b8e0386354c813de0d99bcd2e01a7cc23b1252964d58716",
                      "7dab8c0e26530fcf66a1c30fbdb705df179938210ab607f1c791cf7957794786"}
    if args.checked_batch and digest(substrate) not in substrate_pins:
        parser.error("the substrate has changed; review its patch before building")
    make = ["make", "-s", "--no-print-directory", "-f", "Makefile", "-f", HERE/"scoped-provider.mk", f"OUTPUT={out}"]
    cesta=Path(subprocess.check_output([*make,"open-cli-owner"],cwd=source,text=True).strip()).resolve(strict=True)
    objects = subprocess.check_output([*make,"open-cli-objects"],cwd=source,text=True).splitlines()
    if not objects or any(not (source/f).is_file() for f in objects):
        parser.error("the normal CLI objects are not already built")
    files = sorted({source/f for f in objects} | {p for p in tc.iterdir() if p.suffix in (".h", ".inc", ".c")}
                   | ({substrate} if args.checked_batch else set()))
    def manifest():
        return {f: digest(f) for f in files}
    def fingerprint(inputs):
        stamp = hashlib.sha256()
        for f, h in inputs.items():
            stamp.update(str(f.relative_to(source)).encode()+b"\0"+h.encode()+b"\0")
        return stamp.hexdigest()
    initial = manifest()
    out.mkdir(exist_ok=False)
    # Some module grammars and libraries are located relative to the CLI.
    # Builds and test outputs still go in this new directory.
    for name in ("lib", "langdef"):
        (out/name).symlink_to(source/name, target_is_directory=True)
    subprocess.run([*make,"open-cli-original"],cwd=source,check=True)
    stages=["scoped-provider-v1.patch","scoped-dag-key-check.patch","scoped-counted-changes.patch",
            "scoped-acknowledge-write.patch"]
    variants=[("unit","cetta-unit",stages[:1]),("split","cetta-scoped",stages),
              ("scan","cetta-scan",[*stages,"scoped-full-scan.patch"])]
    if args.price_stages:
        variants.extend((name,"cetta-"+name,stages[:i]) for i,name in enumerate(("dag","counted"),2))
    for variant,exe,patches in variants:
        dest=out/variant
        dest.mkdir()
        for name in PINS:
            shutil.copyfile(tc/name,dest/name)
        for patch in patches:
            subprocess.run(["patch","--batch","--forward","--fuzz=0","-s","-p1","-i",HERE/patch],cwd=dest,check=True)
        cmd=[*make,f"OVERLAY={dest}",f"EXE={exe}",f"TESTS={HERE}"]
        subprocess.run([*cmd,"open-cli-candidate"],cwd=source,check=True)
        if variant=="unit":
            subprocess.run(["python3",HERE/"check_shared_key_cli.py",out/"cetta-original",out/exe],check=True)
        if args.price_stages and variant in ("unit","dag"):
            subprocess.run([*cmd,"open-cli-key-price"],cwd=source,check=True)
        if variant=="split":
            ownership(source,out,cesta,args.coverage,make)
            subprocess.run([*cmd,"open-cli-contract","open-cli-repeat"],cwd=source,check=True)
            subprocess.run([out/"provider-test"],check=True)
    if args.checked_batch:
        dest=out/"checked"
        dest.mkdir()
        shutil.copyfile(substrate,dest/"space.c")
        for name in ("tcalc_space.c","tcalc_core.h","tcalc_cli.h"):
            shutil.copyfile(out/"split"/name,dest/name)
        subprocess.run(["patch","--batch","--forward","--fuzz=0","-s","-p1","-i",HERE/"checked-private-projection.patch"],
                       cwd=dest,check=True)
        subprocess.run([*make,f"OVERLAY={dest}",f"TESTS={HERE}","open-cli-checked"],cwd=source,check=True)
    if args.postings:
        dest=out/"postings"
        dest.mkdir()
        shutil.copyfile(out/"checked/space.c",dest/"space.c")
        subprocess.run(["patch","--batch","--forward","--fuzz=0","-s","-p1","-i",HERE/"literal-member-postings.patch"],
                       cwd=dest,check=True)
        subprocess.run([*make,f"OVERLAY={dest}",f"TESTS={HERE}","open-cli-postings"],cwd=source,check=True)
        subprocess.run([out/"membership-postings"],check=True)
    final = manifest()
    changed = [str(f.relative_to(source)) for f in files if initial[f] != final[f]]
    if changed:
        raise ValueError(f"inputs changed during the build; do not qualify these binaries: {changed}")
    print("linked-input fingerprint:",fingerprint(initial))
    for exe in ("cetta-original",*(exe for _,exe,_ in variants),*(["cetta-bulk"] if args.checked_batch else []),
                *(["cetta-postings"] if args.postings else [])):
        print(exe,digest(out/exe))


if __name__=="__main__":
    main()
