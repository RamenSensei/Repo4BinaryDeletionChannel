"""Find paths in the constants of declaration *values*, independent of index links.
A path demonstrates syntactic dependence. It does not show semantic necessity.
"""
from pathlib import Path
from collections import defaultdict, deque
import sys
principal = ("product_nonattainment cyclic_nonattainment psi_nonattainment "
             "finite_rank_nonattainment uniform_rank_gap maximizers_infinite_rank "
             "nonstationary_gap common_product_gap").split()
entries = ["Paper." + x for x in principal] + [
    "BlockComparison.nonattainment", "ManuscriptPaths.tit_one", "ManuscriptPaths.isit_one"]
chain = ["CyclicFinal.strict_of_system", "StationaryEditWindows.aligned_windows",
         "SharpGain.positive_grids", "SharpGain.sharp_grid_gain", "SharpGrid.phase_grid"]
extra = [
    ("SignedExample.exists_process", "SignedExample.exists_general"),
    ("SignedExample.exists_general", "HiddenSupport.no_nonnegative_terminal"),
    ("HiddenSupport.no_nonnegative_realization", "HiddenSupport.no_nonnegative_terminal"),
    ("OrbitBridge.retained_atom", "OrbitBridge.retained_orbit"),
    ("OrbitBridge.retained_atom", "PeriodicRow.periodic_row_bound"),
    ("OrbitBridge.retained_orbit", "OrbitBridge.agrees"),
    ("OrbitBridge.uniform_mass", "OrbitBridge.raw_indicator"),
    ("QuantifierChecks.no_common_rank_gap", "RankApprox.decreasing_to_zero"),
    ("QuantifierChecks.witnesses", "QuantifierChecks.incompatible"),
    ("SharpGain.sharp_grid_gain", "PhaseCharge.grid_of_genuine"),
    ("SharpGain.sharp_grid_gain", "ScoreGain.edited_info_lower"),
    ("SharpGain.sharp_grid_gain", "CyclicVariation.edited_block_gain"),
    ("SharpGrid.phase_grid", "SharpEdit.buffered"),
    ("SharpGain.positive_grids", "CyclicContrast.contrast"),
    ("StationaryEditWindows.aligned_windows", "StationaryEditWindows.prefix_information"),
    ("StationaryEditWindows.aligned_windows", "Corrections.strict_stationary_improvement"),
    ("EditedProcess.improved_laws", "StationaryEditWindows.aligned_windows"),
    ("EditedProcess.improved_laws", "ManuscriptPaths.realizes"),
    ("BlockComparison.nonattainment", "SharpGain.from_block_gaps"),
    ("BlockComparison.nonattainment", "Paper.operational_eq_capacity")]

def path(graph, start, end):
    start, end = "BDC." + start, "BDC." + end
    queue = deque([[start]])
    seen = {start}
    while queue:
        p = queue.popleft()
        if p[-1] == end:
            return p
        for n in sorted(graph.get(p[-1], set()) - seen):
            seen.add(n)
            queue.append(p + [n])
    raise ValueError(f"No value-dependency path from {start} to {end}")

def audit(graph):
    attained_chain = ["ManuscriptPaths.tit_corollary_two_attained", "ManuscriptPaths.tit_one",
                      "Paper.product_nonattainment", *chain]
    for a,b in zip(attained_chain, attained_chain[1:]):
        if "BDC."+b not in graph["BDC."+a]:
            raise ValueError(f"Missing direct proof reference {a} -> {b}")
    yield ["BDC." + name for name in attained_chain]
    for source in entries:
        yield path(graph, source, chain[0]) + ["BDC."+n for n in chain[1:]]
    for a,b in extra:
        yield path(graph, a, b)

if __name__ == "__main__":
    graph = defaultdict(set)
    for row in Path(sys.argv[1]).read_text().splitlines():
        a, b = row.split("\t")
        graph[a].add(b)
    print("Value references", sum(map(len,graph.values())))
    for p in audit(graph):
        print(" -> ".join(p))
    graph["BDC.SharpGain.sharp_grid_gain"].remove("BDC.SharpGrid.phase_grid")
    try:
        list(audit(graph))
    except ValueError as exc:
        if not str(exc).startswith("Missing direct proof reference"):
            raise
        print("Rejected a graph with the sharp grid step removed")
    else:
        raise ValueError("accepted a broken proof path")
    print("VERIFIED PROOF VALUE PATHS")
