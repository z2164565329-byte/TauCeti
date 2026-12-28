#!/usr/bin/env python3
"""Compile the interval results against the Lean community's RH library.

From a clean RH checkout at the revision below, run
    python3 /path/to/this/verify-with-rh.py
Only ordinary Lake builds take place in the checkout. All adapted sources
and outputs live in a fresh temporary directory. Requires Python 3.9+.
"""
from pathlib import Path
import array
import json
import os
import shutil
import subprocess
import sys
import tempfile

SOURCE = Path(__file__).resolve().parent
RH = "cd181234705059a5719c24808d66945e79a23cab"
TAU = "234714a1a489a8e5fb9e014c0882eb7973da31ee"
MATHLIB = "3b556f815b813d7d43e156c4ffc2c07abb413ce0"
DEPS = """
TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
TauCeti.Analysis.SpecialFunctions.Gamma.Basic
TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
TauCeti.NumberTheory.LSeries.RiemannZeta.FirstRieszSum
TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
TauCeti.NumberTheory.Chebyshev.Basic
TauCeti.NumberTheory.PrimeCounting
TauCeti.NumberTheory.SelbergSieve.BrunTitchmarsh
TauCeti.Analysis.Complex.Hadamard.Riesz
TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
TauCeti.Analysis.SpecialFunctions.Log.Basic
Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
Mathlib.MeasureTheory.Integral.DominatedConvergence
Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
Mathlib.Analysis.SpecialFunctions.Log.Basic
Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
Mathlib.NumberTheory.Harmonic.EulerMascheroni
Mathlib.Data.Nat.Log
Mathlib.Analysis.Complex.ExponentialBounds
Mathlib.Analysis.Real.Pi.Bounds
Mathlib.Analysis.Complex.Trigonometric
Mathlib.Tactic.Linarith
Mathlib.Tactic.LinearCombination
Mathlib.Tactic.Ring
Mathlib.NumberTheory.PrimeCounting
Mathlib.Analysis.Real.Sqrt
Mathlib.Data.Nat.Prime.Defs
""".split()
UNITS = """
TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv.Riesz
TauCeti.NumberTheory.LSeries.RiemannZeta.Riesz.ZeroWeight
TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Dilation
TauCeti.NumberTheory.LSeries.RiemannZeta.Riesz.Geometric
TauCeti.NumberTheory.Chebyshev.LocalPowers
TauCeti.NumberTheory.LSeries.RiemannZeta.Riesz.Step
TauCeti.Analysis.SpecialFunctions.Trigonometric.CosineMajorant
TauCeti.NumberTheory.SelbergSieve.Prime.Triangular
TauCeti.NumberTheory.LSeries.RiemannZeta.Riesz.Cosine
TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv.Riesz.Geometric
TauCeti.NumberTheory.LSeries.RiemannZeta.Riesz.Transfer
TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Triangle
TauCeti.NumberTheory.Chebyshev.RieszTriangle
TauCeti.NumberTheory.Chebyshev.ShortPowers
TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Size
TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Powers
TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Moderate
TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Single
TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Small
TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Initial
TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Eleven
TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Wings
TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Step
TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Budget
TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Balance
TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Local
TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals.Ten
TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals
SevenEighths
""".split()


def replace_once(s, before, after):
    if s.count(before) != 1:
        raise ValueError("Unexpected source version")
    return s.replace(before, after)


def adapted(module, s):
    # Two compatibility changes at the older Tau Ceti revision. They
    # change neither the assumptions nor the conclusions of the application.
    if module.endswith(".Riesz.ZeroWeight"):
        s = replace_once(s, """  have he : 1 - ρ = conj ρ := sub_eq_iff_eq_add.mpr
    ((sub_eq_iff_eq_add.mp (one_sub_conj_eq_of_riemannHypothesis h hρ)).trans (add_comm ..))
""", """  have he : 1 - ρ = conj ρ := by
    apply Complex.ext
    · rw [Complex.sub_re, Complex.one_re, Complex.conj_re,
        riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero.mp h ρ hρ]
      norm_num
    · simp
""")
    if module.endswith(".Riesz.Step"):
        marker = "namespace TauCeti\n"
        s = replace_once(s, marker, """/- Backport of the two elementary count bounds in Tau Ceti 4deea3d,
   TauCeti/NumberTheory/Chebyshev/Basic.lean, lines 122–139.
   The RH project pins a revision from before their addition. -/
namespace Chebyshev

open Finset

/-- If `x ≤ B`, then `θ(x) - θ(y)` is at most `log B` times the number of primes `y < p ≤ x`. -/
theorem theta_sub_theta_le_card_mul_log {y x B : ℝ} (hxB : x ≤ B) :
    θ x - θ y ≤ #((Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime) * log B := by
  rcases le_total y x with hyx | hxy
  · rw [theta_sub_theta_eq_sum_Ioc hyx, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp ↦ ?_
    obtain ⟨hp, hpp⟩ := mem_filter.mp hp
    exact log_le_log (mod_cast hpp.pos)
      (((Nat.le_floor_iff' hpp.ne_zero).mp (mem_Ioc.mp hp).2).trans hxB)
  · rw [Ioc_eq_empty_of_le (Nat.floor_mono hxy), filter_empty, card_empty, Nat.cast_zero,
      zero_mul, sub_nonpos]
    exact theta_mono hxy

/-- For `x ≤ B` and `1 < B`, the number of primes `y < p ≤ x` is at least
`(θ(x) - θ(y)) / log B`. -/
theorem theta_sub_theta_div_log_le_card {y x B : ℝ} (hxB : x ≤ B) (hB : 1 < B) :
    (θ x - θ y) / log B ≤ #((Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime) :=
  (div_le_iff₀ (log_pos hB)).mpr (theta_sub_theta_le_card_mul_log hxB)

end Chebyshev

""" + marker)
    return s


def compile_proof(root, lib, env):
    for mod in UNITS:
        rel = Path(*mod.split(".")).with_suffix(".lean")
        dest = root / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        target = (lib / rel).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists():
            raise RuntimeError(f"Pre-existing output: {target}")
        dest.write_text(adapted(mod, (SOURCE / rel).read_text(encoding="utf-8")), encoding="utf-8")
        print(f"Checking {mod}", flush=True)
        args = ["lean", "--tstack=400000", "-j1", "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
                "-DwarningAsError=true", str(rel), "-o", str(target)]
        subprocess.run(args, cwd=root, env=env, check=True)
    check_axioms(root, env)
    if os.environ.get("SEVEN_PRINT_AXIOMS") != "1":
        return
    audit = root / "Axioms.lean"
    audit.write_text("""import SevenEighths
#print axioms SevenEighths.next_prime
#print axioms SevenEighths.previous_prime
#print axioms SevenEighths.consecutive_gap
#print axioms SevenEighths.carneiro_milinovich_soundararajan
""", encoding="utf-8")
    subprocess.run(["lean", "--tstack=400000", "-j1", audit.name], cwd=root, env=env, check=True)



def check_axioms(root, env):
    """Follow the private proof terms in batches. No cached graph is trusted."""
    todo, done = {"SevenEighths"}, set()
    ids, labels, deps = {}, [], {}
    axioms, unsafe = set(), set()

    def intern(name):
        index = ids.get(name)
        if index is None:
            index = len(labels)
            labels.append(name)
            ids[name] = index
        return index

    def consume(row):
        if len(row) == 2:
            mod, imports = row
            if mod in done:
                raise RuntimeError(f"Repeated module: {mod}")
            done.add(mod)
            todo.update(imports)
            return
        name, kind, refs = row
        i = intern(name)
        if kind == 1:
            axioms.add(i)
        elif kind == 2:
            unsafe.add(i)
        elif kind != 0:
            raise RuntimeError(f"Unexpected kind: {kind}")
        # Take the union for names with multiple generated proofs.
        if i not in deps:
            deps[i] = array.array("I")
        deps[i].extend(map(intern, refs))

    src = SOURCE / "SevenEighthsAudit.lean"
    helper = root / src.name
    shutil.copyfile(src, helper)
    # Compiling the reader only accelerates inspection, never theorem proving.
    if os.environ.get("SEVEN_INTERPRET") == "1" or not shutil.which("leanc", path=env["PATH"]):
        reader = ["lean", "-j1", "--run", helper.name]
    else:
        exe = root / ("audit.exe" if os.name == "nt" else "audit")
        subprocess.run(["lean", "-j1", "-c", "audit.c", helper.name],
                       cwd=root, env=env, check=True)
        subprocess.run(["leanc", "-O1", "-o", str(exe), "audit.c", "-leanshared"],
                       cwd=root, env=env, check=True)
        env = dict(env, LEAN_SYSROOT=subprocess.check_output(
            ["lean", "--print-prefix"], cwd=root, env=env, text=True).strip())
        reader = [str(exe)]
    while todo - done:
        previous = len(done)
        for file, names in [("next.txt", todo - done), ("seen.txt", done)]:
            (root / file).write_bytes("".join(m + "\n" for m in sorted(names)).encode("utf-8"))
        args = reader + ["next.txt", "seen.txt", str(1200 * 1024**2)]
        with subprocess.Popen(args, cwd=root, env=env, stdout=subprocess.PIPE,
                              bufsize=1024 * 1024) as proc:
            try:
                for line in proc.stdout:
                    consume(json.loads(line))
            except BaseException:
                proc.kill()
                raise
            if proc.wait():
                raise RuntimeError(f"Audit reader exited with {proc.returncode}")
        if len(done) == previous:
            raise RuntimeError("No modules read")
        print(f"Read {len(done)} modules, {len(todo - done)} pending", flush=True)
    required = {"propext", "Quot.sound", "Classical.choice"}
    results = ["SevenEighths." + name for name in (
        "next_prime", "previous_prime", "consecutive_gap",
        "carneiro_milinovich_soundararajan")]
    for name in results + ["riemannHypothesis"]:
        seen, queue = set(), [ids[name]]
        while queue:
            i = queue.pop()
            if i in seen:
                continue
            seen.add(i)
            if i not in deps:
                raise RuntimeError(f"Missing declaration: {labels[i]}")
            queue.extend(deps[i])
        used = {labels[i] for i in seen & axioms}
        bad = {labels[i] for i in seen & unsafe}
        print(name, len(seen), "dependencies including root, axioms", sorted(used),
              "partial/unsafe", sorted(bad), flush=True)
        if used != required or bad or ids["riemannHypothesis"] not in seen:
            raise RuntimeError(f"Unexpected dependencies of {name}")
    print("All five closures passed.", flush=True)


def overlay(base, root):
    # Lean resolves a common top-level prefix as a unit. Give the private
    # build its own TauCeti tree, omitting all paths to be rebuilt.
    lib = root / "lib"
    skip = {m.replace(".", "/") for m in UNITS}
    for f in (base / "TauCeti").rglob("*"):
        if not f.is_file() or not f.name.endswith((".olean", ".olean.private", ".olean.server", ".ir")):
            continue
        rel = f.relative_to(base)
        if rel.as_posix().split(".", 1)[0] in skip:
            continue
        dest = lib / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        try:
            os.link(f, dest)
        except OSError:
            shutil.copyfile(f, dest)
    return lib


def run():
    if subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() != RH:
        sys.exit("Run this in the specified clean riemann-hypothesis checkout.")
    pins = {p["name"]: p["rev"] for p in
            json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))["packages"]}
    if pins.get("TauCeti") != TAU or pins.get("mathlib") != MATHLIB:
        sys.exit("Unexpected dependency versions.")
    if sys.argv[1:] != ["--in-lake"]:
        subprocess.run(["lake", "build", "+Main"] + ["+" + m for m in DEPS], check=True)
        subprocess.run(["lake", "env", sys.executable, str(Path(__file__).resolve()),
                        "--in-lake"], check=True)
        return
    base = Path(".lake/packages/TauCeti/.lake/build/lib/lean").resolve()
    if not (base / "TauCeti").is_dir():
        sys.exit("Missing Tau Ceti build.")
    with tempfile.TemporaryDirectory(prefix="seven-", dir=Path(".lake").resolve()) as tmp:
        root = Path(tmp)
        shutil.copyfile("lean-toolchain", root / "lean-toolchain")
        lib = overlay(base, root)
        search = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(lib)] + search), LEAN_NUM_THREADS="1")
        compile_proof(root, lib, env)


if __name__ == "__main__":
    run()
