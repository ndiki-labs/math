#!/usr/bin/env python3
"""Replay the triangle ear cases and the hereditary separator checks."""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from runpy import run_path
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import json
import os

HERE = Path(__file__).resolve().parent
extremal = run_path(str(HERE / "verify-dense-block.py"))["extremal"]
separation_cap = run_path(str(HERE / "verify-minimal-k6.py"))["separation_cap"]


def check_layers(n, degree, induced_cap, core, length, start, end, fixed=1):
    """Exclude all sizes for the layers before an attachment away from the middle."""
    floor = induced_cap(n) + 1
    layers = [5 - fixed] * length
    rounds = []
    while core + start + end + sum(layers) <= n:
        bounds_before = layers.copy()
        checked = []
        for i in range(len(layers)):
            left = start + sum(layers[:i])
            right = core - fixed + end + sum(layers[i + 1:])
            minimum = layers[i] + fixed
            for separator in range(minimum, n - left - right + 1):
                row = separation_cap(n, degree, separator, induced_cap, left, right, separator)
                maximum = row["maximizing_row"]
                checked.append({"layer": i + 1, "left_minimum": left, "right_minimum": right,
                                "order_of_separator": separator, **row})
                if maximum and maximum[-1] >= floor:
                    break
                layers[i] = separator - fixed + 1
                if core + start + end + sum(layers) > n:
                    break
            else:
                rounds.append(checked)
                return {"rounds": rounds, "last_layer_lower_bounds": layers,
                        "excluded_by_separator": i + 1}
            if core + start + end + sum(layers) > n:
                break
        rounds.append(checked)
        if layers == bounds_before:
            return None
    return {"rounds": rounds, "last_layer_lower_bounds": layers,
            "required_vertices": core + start + end + sum(layers)}


def check_orders(density, prior, induced_cap):
    records = {}
    orders = sorted(map(int, prior["hereditary_budgets"]))
    assert orders == [29, 30, *range(32, 42)]
    for n in orders:
        degree = density[str(n)]["minimum_degree_of_minimal_counterexample"]
        assert degree >= 9
        floor = induced_cap(n) + 1
        cut = max(3 * (degree - 2), floor - induced_cap(n - 3) - 3)
        separator = separation_cap(n, degree, 4, induced_cap)
        assert separator["maximizing_row"][-1] < floor
        # With no length 4 to 8 ear and no crossing edge or double attachment,
        # eight layers separate one group of singleton anchors from the other two.
        independent_groups = 3 + 3 * (degree - 2) + 8 * 4
        assert independent_groups > n
        layers = {
            "no_ear_crossing_or_double": check_layers(n, degree, induced_cap, 5, 6, degree - 2, 3, fixed=2),
            "ear4": check_layers(n, degree, induced_cap, 6, 5, degree - 5, 4),
            "ear5": check_layers(n, degree, induced_cap, 7, 4, degree - 6, 4),
        }
        assert all(row is not None for row in layers.values()), n
        records[n] = {
            "minimum_degree": degree,
            "minimum_required_edges": floor,
            "triangle_cut_floor": cut,
            "separator_order_at_most_four": separator,
            "required_vertices_for_three_separated_anchor_groups": independent_groups,
            "layer_checks": layers,
            "incident_floors": {size: floor - induced_cap(max(20, n - size)) for size in range(8, 13)},
        }
    return records


def check_sixth_ear_layers(shapes, budgets, induced_cap):
    examined = {}
    by_order = {}
    for n, internal, central_degree, other_degree, cap, count in shapes:
        degree = budgets[n]["minimum_degree"]
        floor = budgets[n]["incident_floors"][8]
        exterior = n - 8
        min_y, min_b = degree - central_degree, max(4, degree - other_degree)
        assert min_y > 0
        row = by_order.setdefault(n, {"core_order_comparisons": 0, "core_shapes": [],
                                     "excluded_by_incident_floor": 0, "excluded_by_layers": 0})
        row["core_order_comparisons"] += count
        row["core_shapes"].append([internal, central_degree, other_degree, cap, count])
        for y in range(min_y, exterior - min_b + 1):
            for b in range(min_b, exterior - y + 1):
                if internal + y + cap * b < floor:
                    row["excluded_by_incident_floor"] += count
                    continue
                key = (n, y, b)
                if key not in examined:
                    outcome = check_layers(n, degree, induced_cap, 8, 3, y, b)
                    assert outcome is not None, (n, internal, central_degree, other_degree, cap, y, b)
                    examined[key] = {"y": y, "b": b, **outcome}
                row["excluded_by_layers"] += count
    for n, row in by_order.items():
        row["separators"] = [record for (order, _, _), record in sorted(examined.items()) if order == n]
    return by_order


def replay_ears(budgets, induced_cap):
    request = "".join(f"{n} {row['minimum_degree']} " +
                      " ".join(str(value) for value in row["incident_floors"].values()) + "\n"
                      for n, row in budgets.items())
    with TemporaryDirectory(prefix="erdos556-triangle-") as directory:
        executable = Path(directory) / "triangle-ears"
        run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-Wall", "-Wextra", "-pedantic",
             str(HERE / "verify-minimal-triangle-ears.cpp"), "-o", str(executable)], check=True)
        jobs = [("short", "0", "1"), *(("long", str(shard), "12") for shard in range(12))]

        def run_shard(job):
            return check_output([str(executable), *job], input=request, text=True).splitlines()

        with ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 1)) as pool:
            transcripts = list(pool.map(run_shard, jobs))
    # Sum identical row keys across the disjoint multiset shards.
    totals = {}
    for line in (line for transcript in transcripts for line in transcript):
        tag, length, *values = line.split()
        column_count = {"screened": 0, "profiles": 1, "layers": 5}.get(tag, 1)
        key = (tag, length, *values[:column_count])
        data = list(map(int, values[column_count:]))
        previous = totals.setdefault(key, Counter())
        previous.update(dict(enumerate(data)))
    lines = [" ".join([*key, *(str(row[i]) for i in range(len(row)))])
             for key, row in sorted(totals.items())]
    tests = {length: {"attachment_cap_histogram": {}, "order_checks": {}, "attachment_lifts": {}}
             for length in (4, 5, 6, 7, 8)}
    shapes = []
    for line in lines:
        tag, *values = line.split()
        length, *values = map(int, values)
        entry = tests[length]
        if tag == "screened":
            entry["excluded_before_enumerating_chords"] = values[0]
        elif tag == "profiles":
            cap, count = values
            entry["attachment_cap_histogram"][cap] = count
        elif tag == "order":
            n, edges, neighborhoods, deficit, remaining = values
            entry["order_checks"][n] = {"excluded_by_incident_edges": edges,
                                        "excluded_by_neighborhood_size": neighborhoods,
                                        "excluded_by_attachment_deficit": deficit,
                                        "remaining": remaining}
        elif tag == "lifts":
            (n, bases, checked, allowed, missing, singleton, recombined, pair_deficit,
             empty_neighbors, checked_pairs, allowed_pairs) = values
            entry["attachment_lifts"][n] = {
                "base_comparisons": bases, "checked_profiles": checked, "allowed_profiles": allowed,
                "excluded_by_missing_label": missing, "excluded_by_singleton_demand": singleton,
                "excluded_by_recomputed_bounds": recombined, "excluded_by_adjacent_profile_deficit": pair_deficit,
                "excluded_by_empty_neighbors": empty_neighbors, "checked_profile_pairs": checked_pairs,
                "allowed_profile_pairs": allowed_pairs,
            }
        elif tag == "layers":
            assert length == 6
            shapes.append(values)
        else:
            assert tag in ("repeat", "extra")
            n, count = values
            entry.setdefault(tag, {})[n] = count
    for length, entry in tests.items():
        count = sum(entry["attachment_cap_histogram"].values())
        entry["core_count_after_chord_screen"] = count
        assert count > 0 and set(entry["order_checks"]) == set(budgets)
        assert all(sum(row.values()) == count for row in entry["order_checks"].values())
        if length < 7:
            assert not entry["attachment_lifts"]
            continue
        for n, row in entry["order_checks"].items():
            lift = entry["attachment_lifts"].get(n)
            repeats = entry.get("repeat", {}).get(n, 0)
            assert row["remaining"] == repeats + (lift["base_comparisons"] if lift else 0)
            if lift:
                assert lift["base_comparisons"] == sum(value for key, value in lift.items()
                                                        if key.startswith("excluded_by_"))
    tests[6]["coupled_layer_checks"] = check_sixth_ear_layers(shapes, budgets, induced_cap)
    return tests


def check_ramsey_conclusion(density, budgets):
    def record(name):
        return json.loads((HERE / (name + "-certificate.json")).read_bytes())

    assert record("stable17-seven")["status"] == "EXCLUDED"
    dense = record("dense-block")
    assert dense["block_thresholds"]["density_threshold"] == (41 * 40 // 2 + 2) // 3 == 274
    remaining = dense["remaining_largest_block_orders"]
    assert remaining == list(range(33, 42))
    for order in range(33, 40):
        name = f"block{order}" if order <= 37 else (
            "block38-closure" if order == 38 else "block39-cycle10")
        result = record(name)
        assert result.get("excluded_largest_block_order", result.get("excluded_block_order")) == order
        remaining = [value for value in remaining if value != order]
        assert remaining == result["remaining_largest_block_orders"]
    assert remaining == [40, 41]
    assert record("block40-41-pivot")["induced_k55_order_40_excluded"]
    assert record("block41-k55")["induced_k55_excluded_at_block_order_41"]
    assert record("block41-k55")["remaining_minimal_orders"] == list(budgets)
    assert record("block40-41-k8")["k8_excluded_at_block_orders"] == remaining
    assert record("minimal-odd-girth5")["triangle_free_minimal_graph_excluded"]
    assert record("minimal-odd-girth7")["odd_girth7_excluded_in_minimal_graph"]
    assert record("minimal-odd-girth9")["odd_girth_at_least_9_excluded_in_minimal_graph"]
    for size in (4, 5, 6, 7):
        assert record(f"minimal-k{size}")[f"k{size}_excluded_in_minimal_graph"]
    edge_cap_by_order = {order: density[str(order)]["edge_cap"] for order in remaining}
    assert edge_cap_by_order == {40: 265, 41: 273}
    assert all(edge_cap_by_order[order] + extremal(42 - order) < 274 for order in remaining)

    # A four-block colouring of K40. Colour zero is inside each block.
    # The two off-diagonal colours are checked against their bipartitions.
    block_size = 10
    assert block_size < 11 and 4 * block_size == 40
    sides = {1: [0, 1, 0, 1], 2: [0, 0, 1, 1]}
    for u in range(4):
        for v in range(u + 1, 4):
            colour = 1 if u // 2 == v // 2 else 2
            assert sides[colour][u] != sides[colour][v]
    return {"ramsey_number": 41, "certified_lower_bound": 41, "certified_upper_bound": 41,
            "edge_caps_at_block_orders": edge_cap_by_order,
            "largest_block_orders_before_hereditary_exclusion": remaining,
            "remaining_minimal_orders": []}


def main():
    prior = json.loads((HERE / "minimal-k4-certificate.json").read_bytes())
    pivot = json.loads((HERE / "block40-41-pivot-certificate.json").read_bytes())
    density = pivot["conditional_hereditary_reduction"]
    assert prior["k4_excluded_in_minimal_graph"] and prior["remaining_minimal_clique_numbers"] == [3]

    def induced_cap(order):
        if order < 20:
            return extremal(order)
        return density[str(order)]["edge_cap"]

    budgets = check_orders(density, prior, induced_cap)
    ears = replay_ears(budgets, induced_cap)
    print(json.dumps({"schema_version": "episteme.research.erdos-556-c11-minimal-triangle.v1",
                      "triangle_excluded_in_minimal_graph": True,
                      "remaining_minimal_clique_numbers": [],
                      "ear_census": ears, "hereditary_budgets": budgets,
                      "conclusion": check_ramsey_conclusion(density, budgets)},
                     ensure_ascii=False, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
