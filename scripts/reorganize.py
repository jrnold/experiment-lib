"""Split ExperimentLib/ into Core/, Papers/<paper>/ and Results/.

- Core/: definitions and tools that belong to no paper (graphs, designs, exposure, probability).
- Papers/<paper>/: formalizations of published papers, including counterexamples to their
  printed statements and the witnesses for those files.
- Results/: new results (the clustersel estimators and design questions), with their witnesses.

Moves files with `git mv`, then rewrites module names in `import` lines of every .lean file and
in `ExperimentLib.lean`, and rewrites module paths and names in README.md and docs/.
Namespaces and declaration names are unchanged. Re-runnable: files already moved, or not
present (for example a module another branch has not merged yet), are skipped.

Run from the project directory: `python3 scripts/reorganize.py [--dry-run]`.
"""

import argparse
import re
import subprocess
from pathlib import Path

ROOT = "ExperimentLib"

CORE = {
    "Graph": "Graph", "GraphBall": "GraphBall", "Estimator": "Estimator",
    "Exposure": "Exposure/Exposure", "ExposureCluster": "Exposure/ExposureCluster",
    "ExposureMapping": "Exposure/ExposureMapping", "ExposureHajek": "Exposure/ExposureHajek",
    "MixedDesign": "Design/MixedDesign", "MixedSplit": "Design/MixedSplit",
    "MixtureDesign": "Design/MixtureDesign", "RandomRanking": "Design/RandomRanking",
    "SaturationDesign": "Design/SaturationDesign", "ErdosRenyi": "Design/ErdosRenyi",
    "BernoulliPoly": "Design/BernoulliPoly",
    "LinearUnbiased": "Model/LinearUnbiased",
    "NeighborhoodInterference": "Model/NeighborhoodInterference",
    "ReferenceGroups": "Model/ReferenceGroups", "DirectIndirect": "Model/DirectIndirect",
    "Dyadic": "Dyadic/Dyadic", "DyadicWeights": "Dyadic/DyadicWeights",
    "DyadicVariance": "Dyadic/DyadicVariance", "Witness/Dyadic": "Dyadic/Witness",
    "Hoeffding": "Probability/Hoeffding", "FibreExpectation": "Probability/FibreExpectation",
    "Deps/GrowingDegreeCLT": "Probability/GrowingDegreeCLT", "Deps/Harris": "Probability/Harris",
    "Deps/Ibragimov": "Probability/Ibragimov", "Deps/Packing": "Probability/Packing",
    "Witness/Deps": "Probability/Witness",
}

RESULTS = {
    "LinearExposure": "LinearExposure", "Variance": "Variance",
    "Witness/RandomEffects": "WitnessRandomEffects",
    "BiasAwarePower": "BiasAwarePower", "Uncovered": "Uncovered",
    "AsymUncovered": "AsymUncovered", "CPM": "CPM", "SnipeVariance": "SnipeVariance",
    "DiffInMeans": "DiffInMeans",
    "HajekRatio": "Hajek/HajekRatio", "HajekLeading": "Hajek/HajekLeading",
    "HajekExposure": "Hajek/HajekExposure", "Witness/HajekExposure": "Hajek/Witness",
    "Scaling": "Scaling", "Witness/Scaling": "WitnessScaling",
    "Enrollment": "Enrollment", "Witness/Enrollment": "WitnessEnrollment",
    "Regression": "Regression/Regression", "Witness/Regression": "Regression/Witness",
    "RegressionDebiased": "Regression/RegressionDebiased",
    "Witness/RegressionDebiased": "Regression/WitnessDebiased",
    "MixedSelection": "MixedSelection", "Witness/MixedSelection": "WitnessMixedSelection",
}

# paper folder -> modules (witness files map to <folder>/Witness)
PAPERS = {
    "Viviano": ["WorstCaseBias", "RuleOfThumb", "SDPIdentities", "CrossCluster",
                ("Witness/Viviano", "Witness")],
    "EichhornKhanUganderYu": ["Snipe"],
    "EcklesKarrerUgander": ["BiasReduction", "BalancedBias", "HajekGap",
                            ("Witness/BiasReduction", "Witness")],
    "Leung2022": ["Leung", "LeungCLT", "LeungGeometry", "LeungGrid", "LeungGridCLT",
                  "LeungLowerBound", "LeungSuperpop", "LeungVarEst", "LeungVariance",
                  "LeungWitness", ("Witness/LeungGrid", "WitnessGrid"),
                  ("Witness/LeungLowerBound", "WitnessLowerBound"),
                  ("Witness/LeungSuperpop", "WitnessSuperpop")],
    "UganderKarrerBackstromKleinberg": ["Ugander", "UganderAsymptotic", "UganderGrowth",
                                        ("Witness/Ugander", "Witness")],
    "AronowSamii": ["AronowSamii", "AronowSamiiAsymptotic", "AronowSamiiSim",
                    ("Witness/AronowSamii", "Witness")],
    "JiangWang": ["JiangWang", "JiangWangTheorem1", "JiangWangAlgorithm1",
                  "JiangWangAlgorithm2", "JiangWangCLT", "JiangWangUpper", "JiangWangCycle",
                  "JiangWangExtrapolation", "JiangWangWitness", ("Witness/JiangWang", "Witness")],
    "UganderYin": ["UganderYin", "UganderYinVariance", "UganderYinThreeNet", "UganderYinBias",
                   "UganderYinMixing", "UganderYinComplete", "UganderYinAsymptotic",
                   "UganderYinPairedParity", ("Witness/UganderYin", "Witness")],
    "SussmanAiroldi": ["SussmanAiroldi", "SussmanAiroldiLUE", "SussmanAiroldiMIV",
                       "SussmanAiroldiSANIA", "SussmanAiroldiSANASIA", "SussmanAiroldiSnipe",
                       ("Witness/SussmanAiroldi", "Witness")],
    "BasseAiroldi": ["BasseAiroldi", "BasseAiroldiNetwork", "BasseAiroldiAsymptotic",
                     ("Witness/BasseAiroldi", "Witness")],
    "HuLiWager": ["HuLiWager", "HuLiWagerExamples", "HuLiWagerExample3",
                  ("Witness/HuLiWager", "Witness")],
    "DengLi": ["DengLiDyadic"],
    "LiMiao": ["LiMiaoDyadic"],
    "WeinsteinNevo": ["WeinsteinNevo"],
    "LiWager": ["LiWager", "LiWagerCLT"],
    "ParkWager": ["ParkWager", "ParkWagerCLT"],
    "SpilloverHeterogeneity": ["SpilloverHeterogeneity", "SpilloverHeterogeneityCLT",
                               ("Witness/SpilloverHeterogeneity", "Witness")],
    "WangJetsupphasuk": ["WangJetsupphasuk", "WangJetsupphasukHAC", "WangJetsupphasukSeq"],
    "DifferencesInNeighbors": ["DifferencesInNeighbors", "DifferencesInNeighborsCLT",
                               ("Witness/DifferencesInNeighbors", "Witness")],
    "Pollmann": ["SpatialTreatment", "Pollmann", "PollmannCLT", "PollmannVariance",
                 ("Witness/Pollmann", "Witness")],
    "FaridaniLeung": ["FaridaniLeung", "FaridaniLeungVariance", "FaridaniLeungWitness"],
    "Ogburn": ["Ogburn"],
    "NeymanJackknife": ["NeymanJackknife"],
}

BIPARTITE = "Bipartite"  # moved whole to Papers/Bipartite/ (Harshaw et al.)


def build_map(proj: Path) -> dict[str, str]:
    m: dict[str, str] = {}
    for old, new in CORE.items():
        m[old] = f"Core/{new}"
    for old, new in RESULTS.items():
        m[old] = f"Results/{new}"
    for folder, mods in PAPERS.items():
        for x in mods:
            old, new = x if isinstance(x, tuple) else (x, x)
            m[old] = f"Papers/{folder}/{new}"
    for f in sorted((proj / ROOT / BIPARTITE).glob("*.lean")):
        m[f"{BIPARTITE}/{f.stem}"] = f"Papers/{BIPARTITE}/{f.stem}"
    return m


def mod(path: str) -> str:
    return f"{ROOT}." + path.replace("/", ".")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    a = ap.parse_args()
    proj = Path.cwd()
    m = build_map(proj)
    news = list(m.values())
    assert len(news) == len(set(news)), "duplicate targets"

    present = {str(p.relative_to(proj / ROOT))[:-5] for p in (proj / ROOT).rglob("*.lean")}
    unmapped = sorted(p for p in present if p not in m and p not in news)
    if unmapped:
        raise SystemExit(f"unmapped modules (add them to the map): {unmapped}")

    moved = 0
    for old, new in m.items():
        src, dst = proj / ROOT / f"{old}.lean", proj / ROOT / f"{new}.lean"
        if not src.exists():
            continue
        moved += 1
        if a.dry_run:
            print(f"mv {old} -> {new}")
            continue
        dst.parent.mkdir(parents=True, exist_ok=True)
        tracked = subprocess.run(["git", "ls-files", "--error-unmatch", str(src)],
                                 capture_output=True).returncode == 0
        if tracked:
            subprocess.run(["git", "mv", str(src), str(dst)], check=True)
        else:
            src.rename(dst)
    print(f"{moved} files to move")
    if a.dry_run:
        return

    # module-name rewrites, longest names first so prefixes never match early
    pairs = sorted(((mod(o), mod(n)) for o, n in m.items()), key=lambda t: -len(t[0]))
    mod_re = re.compile(r"(?<![\w.])(" + "|".join(re.escape(o) for o, _ in pairs) + r")(?![\w])")
    mod_new = dict(pairs)
    path_pairs = {f"{ROOT}/{o}.lean": f"{ROOT}/{n}.lean" for o, n in m.items()}
    path_re = re.compile(r"(?<![\w/])(" + "|".join(
        re.escape(o) for o in sorted(path_pairs, key=len, reverse=True)) + r")")

    imp_re = re.compile(r"^((?:public |private )?import )(ExperimentLib\.[\w.]+)\s*$", re.M)

    def fix_imports(text: str) -> str:
        return imp_re.sub(lambda t: t.group(1) + mod_new.get(t.group(2), t.group(2)), text)

    for f in list((proj / ROOT).rglob("*.lean")) + [proj / f"{ROOT}.lean"]:
        t = f.read_text()
        u = path_re.sub(lambda x: path_pairs[x.group(1)], fix_imports(t))
        if u != t:
            f.write_text(u)

    docs = [proj / "README.md"] + list((proj / "docs").rglob("*.md"))
    for f in docs:
        t = f.read_text()
        u = path_re.sub(lambda x: path_pairs[x.group(1)], t)
        u = mod_re.sub(lambda x: mod_new[x.group(1)], u)
        if u != t:
            f.write_text(u)
    for d in sorted((proj / ROOT).rglob("*"), reverse=True):
        if d.is_dir() and not any(d.iterdir()):
            d.rmdir()


if __name__ == "__main__":
    main()
