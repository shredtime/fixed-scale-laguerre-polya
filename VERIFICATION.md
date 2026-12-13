# Verifying the characterization

The principal theorem is `NeonLean.characterization` in [the last module](NeonLean/L4/Characterization.lean). The [correspondence guide](FORMALIZATION.md) explains the definitions. [Check.lean](Check.lean) requests the type, the axioms of four statements and the definitions of their inputs. [Indexed.lean](Indexed.lean) expresses the theorem with explicit finite tuples and a prescribed polynomial. [L4Sequence.lean](L4Sequence.lean) checks the supplementary convergence assertion in Proposition 8.4.

## Inputs and integrity

Use a fresh extraction with no local compiled proof artifacts. Compare the SHA3-256 digest of the uploaded ZIP with the corresponding entry in the release asset `ARTIFACTS.sha3-256` before extracting it. Inside the extracted directory this Python 3 check compares every listed file to [the manifest](SHA3-256SUMS.txt). The manifest excludes itself. The file hashes measure integrity relative to the manifest. They do not authenticate the publisher.

```python
from pathlib import Path
from hashlib import sha3_256

for row in Path("SHA3-256SUMS.txt").read_text(encoding="utf-8").splitlines():
    digest, name = row.split("  ", 1)
    if sha3_256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit("Mismatch in " + name)
print("All listed files match")
```

Use `leanprover/lean4:v4.36.0`, Lean revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Mathlib is locked to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Preserve [the lockfile](lake-manifest.json). Compare the nine package checkouts to their `rev` fields, including inherited dependencies. Branch names in `inputRev` describe the upstream request. The lockfile supplies the exact resolved commits.

## Lake workflow

Use an environment where dependency acquisition is permitted or the correct dependencies are already provisioned. Elan, Lake, upstream build scripts and the optional Mathlib cache command can access the network. For a strictly offline check use the direct procedure below. First install the pinned public toolchain and provision the locked packages. With network access, `lake exe cache get` is the usual optional step for downloading compiled Mathlib dependencies. Do not update the manifest. Run the following from the project root.

```sh
lean --version
lake build NeonLean.L4
lake env lean Check.lean
lake env lean -o .lake/build/lib/lean/Indexed.olean Indexed.lean
lake env lean -o .lake/build/lib/lean/L4Sequence.olean L4Sequence.lean
lake env lean -j1 --run ReplaySet.lean modules.txt NeonLean.characterization NeonLean.manuscript_characterization NeonLean.fixed_scale_characterization NeonLean.mixed_scale_forward L5Indexed.indexed NeonLean.TestNonneg.ordinary_exhaustion
```

Check the exit status of every command. Use the explicit `NeonLean.L4` target. The older `NeonLean` umbrella is one of its imports. The [manifest of modules](modules.txt) is for replay. It names the 94 library modules and both supplemental checks. The two check programs themselves introduce no assumptions into the theorem. Run the verifier only on trusted Lean libraries and compiled inputs. Its diagnostic output includes local file paths.

## Direct offline workflow

Point `LEAN_SYSROOT` at the installed Lean distribution. Use its actual `bin/lean` executable (`lean.exe` on Windows). Avoid toolchain shims. In a fresh extraction, create an empty `objects` directory. Set `LEAN_PATH` to its absolute path, then each public package's `.lake/build/lib/lean` directory in reverse lockfile order, then the toolchain's `lib/lean`. Use the operating system's path separator. These paths must contain no previously compiled project modules. Only use an existing, trusted, version-matched cache. Keep all build products out of the release.

The following Python 3 code runs ordinary Lean in dependency order after that setup. Set `LEAN_EXE` to the absolute path of that executable. It assumes the current project's single-line imports. This serial recipe uses the same compiler inputs as the direct build. Independent modules may also be processed concurrently.

```python
import os, re, subprocess
from pathlib import Path

lean = os.environ["LEAN_EXE"]
objects = Path("objects").resolve()
if not objects.is_dir() or any(objects.iterdir()):
    raise SystemExit("Expected an empty objects directory")
modules = Path("modules.txt").read_text(encoding="utf-8").splitlines()
built = set()

def build(name):
    if name in built:
        return
    src = Path(name.replace(".", "/") + ".lean")
    text = src.read_text(encoding="utf-8")
    for dep in re.findall(r"^(?:public )?import (NeonLean[\w.]*)", text, re.M):
        build(dep)
    dst = objects / src.with_suffix(".olean")
    dst.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run([lean, "-o", str(dst), src.as_posix()], check=True)
    built.add(name)

for name in modules:
    build(name)
if built != set(modules) or len(built) != 96:
    raise SystemExit("Check module coverage")
subprocess.run([lean, "Check.lean"], check=True)
targets = ["NeonLean.characterization", "NeonLean.manuscript_characterization",
           "NeonLean.fixed_scale_characterization", "NeonLean.mixed_scale_forward",
           "L5Indexed.indexed", "NeonLean.TestNonneg.ordinary_exhaustion"]
subprocess.run([lean, "-j1", "--run", "ReplaySet.lean", "modules.txt", *targets],
               check=True)
```

## Observed results

For v1.0.1, a fresh run of `Check.lean` and a focused kernel replay reproduced the v1.0.0 output below. The check used the pinned toolchain and 284 previously compiled object parts from the package-aware build described below. Their SHA3-256 digests matched the recorded values. All 102 formal verification inputs were byte-for-byte identical to v1.0.0. The [README](README.md) reproduces the output of `#check NeonLean.characterization`. To inspect the assumptions, run `#print axioms NeonLean.characterization` after `import NeonLean.L4`.

### Original v1.0.0 builds

Two fresh source builds on Windows x64 each compiled all 94 library modules plus the indexed statement and the ordinary convergence supplement. Each passed the check program and joint kernel replay. Both reported exactly 65,197 declarations reachable from the main theorem, including 556 local declarations. The two runs gave identical theorem checks and transitive axiom sets.

Both used the direct compiler with public package caches. The first omitted Lake package metadata. The second also supplied a minimal Lean setup JSON file for each library module with its name, package `NeonLean` and `isModule` set to true. The second build reproduced the 282 previously recorded library object parts byte for byte. The direct build without package metadata produced different binary digests. The proof checked in both cases. Binary identity is a separate test from checking the theorem. The Lake workflow above is provided for convenience and was not used for these two runs.

The excerpts below omit absolute paths. Compare the actual output, including the names of the three axioms. A successful invocation of `#print axioms` alone does not test that the set has the expected members.

```text
NeonLean.characterization (s : NeonLean.GroupedScales) (r : ℕ) (c : ℝ) (hc : 0 < c) (f : ℂ → ℂ)
  (hf : NeonLean.IsRealEntire f) :
  (∃ p,
      (∀ (n : ℕ), NeonLean.IsRealRooted (p n)) ∧
        TendstoLocallyUniformly (fun n => NeonLean.evalComplex (p n)) f Filter.atTop) ↔
    NeonLean.PolynomialTestNonneg (s.polynomial r c) f
'NeonLean.characterization' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonLean.manuscript_characterization' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonLean.fixed_scale_characterization' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeonLean.mixed_scale_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
BASE Mathlib, 11125 modules, no local modules
CODEGEN excluded by Lean.Replay: NeonLean.pairedRoots._unsafe_rec unsafe=false partial=true
REPLAY accepted modules=96 declarations=834 theorems=674
CLOSURE LOGICAL total=66220 local=834 axioms=[Classical.choice, Quot.sound, propext]
CLOSURE ALL total=66221 local=835 axioms=[Classical.choice, Quot.sound, propext]
CLOSURE NeonLean.characterization total=65197 local=556 axioms=[Classical.choice, Quot.sound, propext]
CLOSURE NeonLean.manuscript_characterization total=65196 local=555 axioms=[Classical.choice, Quot.sound, propext]
CLOSURE NeonLean.fixed_scale_characterization total=65117 local=494 axioms=[Classical.choice, Quot.sound, propext]
CLOSURE NeonLean.mixed_scale_forward total=59721 local=469 axioms=[Classical.choice, Quot.sound, propext]
CLOSURE L5Indexed.indexed total=65207 local=557 axioms=[Classical.choice, Quot.sound, propext]
CLOSURE NeonLean.TestNonneg.ordinary_exhaustion total=59734 local=473 axioms=[Classical.choice, Quot.sound, propext]
OK joint kernel replay and raw expression audit
```

[ReplaySet.lean](ReplaySet.lean) loads Mathlib as its base, reads the public, server and private parts of each library module plus the two standalone objects, checks duplicates and feeds the distinct logical declarations jointly to Lean's kernel. It checks the resulting types and traverses constants in expressions, including theorem values. It rejects unexpected postulates. One generated partial definition, `NeonLean.pairedRoots._unsafe_rec`, is excluded by Lean's replay semantics. The verifier inspects it separately and rejects any path from a logical declaration to that helper. Identical repeated equation theorems are counted once. Declaration counts can depend on the compiler and imports.

The local builds share the same machine, Lean kernel implementation and cached public libraries. Neither Lean nor the public dependencies were rebuilt from source. Checking a revision does not establish the provenance of every cached binary. The indexed restatement uses the same mathematical proof. Neither replay nor the axiom check certifies the correspondence of the prose, priority or peer review.

## Manuscript formats

The PDF was typeset from the Markdown with a mathematical layout engine. The standalone LaTeX source also compiled successfully in the release check using Tectonic with its locally cached packages. Its output can differ in layout and fonts. Consult the source alongside the PDF for symbols that extract poorly as text.
