import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import lake_profile


TOOL = Path(lake_profile.__file__).resolve()
MANIFEST = {"version": "1.3.0", "packagesDir": ".lake/packages", "name": "probe",
            "lakeDir": ".lake", "fixedToolchain": False, "packages": []}


def entry(name):
    return {"type": "path", "scope": "", "name": name, "manifestFile": "lake-manifest.json",
            "inherited": False, "dir": name, "configFile": "lakefile.toml"}


class LakeProfileTest(unittest.TestCase):
    def test_local_packages_distinguishes_profile_and_missing_roots(self):
        with tempfile.TemporaryDirectory(prefix="lake-profile-inventory-") as temporary:
            parent = Path(temporary).resolve()
            root = parent / "root"
            root.mkdir()
            for name in ("common", "feature", "replacement"):
                (parent / name).mkdir()
            manifest = root / "lake-manifest.json"
            ordinary = [dict(entry("common"), dir="../common"), entry("missing"),
                        {"type": "git", "name": "external"}]
            manifest.write_text(json.dumps({**MANIFEST, "packages": ordinary}))
            (root / "feature-packages.json").write_text(json.dumps({
                "version": MANIFEST["version"], "packages": [
                    dict(entry("feature"), dir="../feature"),
                    dict(entry("external"), dir="../replacement"),
                ],
            }))
            front = [sys.executable, str(TOOL), "--project", str(root)]

            def packages(profile):
                command = subprocess.check_output([*front, profile, "local-packages"], text=True)
                packet = json.loads(command)
                self.assertEqual(packet, lake_profile.local_packages(root, profile))
                return {row["name"]: row for row in packet["packages"]}

            base = packages("ordinary")
            selected = packages("feature")
            self.assertEqual(set(base), {"common", "missing"})
            self.assertEqual(selected["common"], dict(name="common", directory=str(parent / "common"),
                                                       present=True, origin="manifest"))
            self.assertEqual(selected["external"], dict(name="external", directory=str(parent / "replacement"),
                                                         present=True, origin="override"))
            self.assertEqual(selected["feature"]["directory"], str(parent / "feature"))
            self.assertFalse(selected["missing"]["present"])
            self.assertFalse((root / ".lake").exists())
            manifest.write_text(json.dumps({**MANIFEST, "packages": [*ordinary, entry("common")]}))
            with self.assertRaisesRegex(ValueError, "duplicate package"):
                lake_profile.local_packages(root, "feature")

    def test_interleaved_builds_preserve_the_ordinary_profile(self):
        with tempfile.TemporaryDirectory(prefix="lake-profile-") as temporary:
            root = Path(temporary)
            feature = root / "feature"
            feature.mkdir()
            (feature / "lakefile.toml").write_text('name = "feature"\n[[lean_lib]]\nname = "Feature"\n')
            (feature / "Feature.lean").write_text("def featureWeight : Nat := 1\n")
            (feature / "lake-manifest.json").write_text(json.dumps({**MANIFEST, "name": "feature"}))
            common = root / "common"
            common.mkdir()
            (common / "lakefile.toml").write_text('name = "common"\n[[lean_lib]]\nname = "Common"\n')
            (common / "Common.lean").write_text("def ordinaryWeight : Nat := 7\n")
            (common / "lake-manifest.json").write_text(json.dumps({**MANIFEST, "name": "common"}))
            (root / "lake-manifest.json").write_text(json.dumps({**MANIFEST, "packages": [entry("common")]}))
            packages = root / "feature-packages.json"
            optional = {"version": MANIFEST["version"], "packages": [entry("feature")]}
            packages.write_text(json.dumps(optional))
            config = root / "lakefile.lean"
            config.write_text('''import Lake
open Lake DSL
package probe
require common from "common"
meta if (get_config? feature).isSome then
  require feature from "feature"
lean_lib Probe
meta if (get_config? feature).isSome then
  lean_lib Integration
''')
            (root / "Probe.lean").write_text("import Common\nexample : ordinaryWeight = 7 := rfl\n")
            (root / "Integration.lean").write_text("import Probe\nimport Feature\nexample : ordinaryWeight + featureWeight = 8 := rfl\n")
            front = [sys.executable, str(TOOL), "--project", str(root), "feature"]

            def run(args, ok=True):
                result = subprocess.run(args, cwd=root, capture_output=True, text=True, timeout=60)
                log = result.stdout + result.stderr
                self.assertEqual(result.returncode == 0, ok, log)
                return log

            run(["lake", "build", "Probe"])
            traces = root / ".lake/config/0"
            ordinary = [traces / f"lakefile.{ext}" for ext in ("olean", "olean.trace")]
            parts = {p: p.read_bytes() for p in ordinary}
            run([*front, "build", "Integration"])
            run(["lake", "build", "--no-build", "Probe"])
            run([*front, "build", "--no-build", "Integration"])
            run(["lake", "build", "--no-build", "Probe"])
            self.assertEqual({p: p.read_bytes() for p in ordinary}, parts)
            for name, prefix in (("ordinary", ["lake"]), ("feature", front)):
                declared = {Path(p["directory"]) for p in lake_profile.local_packages(root, name)["packages"]}
                search = set(Path(d).resolve() for d in run([*prefix, "env", "printenv", "LEAN_SRC_PATH"])
                             .strip().split(os.pathsep))
                self.assertEqual(declared & {common, feature}, search & {common, feature})
            profile = list(traces.glob("lakefile.profile-*.olean.trace"))
            self.assertEqual(len(profile), 1)
            self.assertEqual(json.loads(profile[0].read_bytes())["options"], {"feature": ""})

            # The unisolated invocation reproduces the original failure.
            run(["lake", "-R", "-Kfeature", f"--packages={packages}", "env", "true"])
            self.assertIn("dependency 'feature' not in manifest", run(["lake", "env", "true"], ok=False))
            isolated = [sys.executable, str(TOOL), "--project", str(root), "ordinary"]
            poisoned = {p: p.read_bytes() for p in ordinary}
            run([*isolated, "env", "true"])
            run([*isolated, "build", "--no-build", "Probe"])
            self.assertEqual({p: p.read_bytes() for p in ordinary}, poisoned)
            self.assertIn("dependency 'feature' not in manifest", run(["lake", "env", "true"], ok=False))
            run(["lake", "-R", "env", "true"])

    def test_content_addressed_profile_merge_and_conflict(self):
        with tempfile.TemporaryDirectory(prefix="lake-profile-options-") as temporary:
            root = Path(temporary)
            source = root / "lakefile.lean"
            source.write_text("import Lake\n")
            for name in ("one", "two"):
                (root / f"{name}-packages.json").write_text(json.dumps({"version": "1.3.0", "packages": [entry(name), entry("shared")]}))
            a = lake_profile.profile_options(root, "one+two")
            self.assertEqual(a, lake_profile.profile_options(root, "two+one"))
            self.assertEqual(a[2:4], ["-Kone", "-Ktwo"])
            path = Path(a[1]); self.assertFalse(path.is_symlink())
            self.assertEqual(path.read_bytes(), source.read_bytes())
            merged = json.loads(Path(a[4].split("=", 1)[1]).read_bytes())["packages"]
            self.assertEqual({row["name"] for row in merged}, {"one", "two", "shared"})
            self.assertEqual(len(merged), 3)
            source.write_text("import Lake\n-- changed configuration\n")
            self.assertNotEqual(a[1], lake_profile.profile_options(root, "one+two")[1])
            (root / "two-packages.json").write_text(json.dumps({"version": "1.3.0", "packages": [{**entry("shared"), "dir": "other"}]}))
            with self.assertRaisesRegex(ValueError, "conflicting overrides"):
                lake_profile.profile_options(root, "one+two")
            with self.assertRaisesRegex(ValueError, "cannot be combined"):
                lake_profile.profile_options(root, "ordinary+one")


if __name__ == "__main__":
    unittest.main()
