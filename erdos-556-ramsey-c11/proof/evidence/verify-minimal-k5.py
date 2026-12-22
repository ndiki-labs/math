#!/usr/bin/env python3
"""Replay the K5 ear cases and the hereditary separator checks."""

from pathlib import Path
from runpy import run_path
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import json
import os

HERE = Path(__file__).resolve().parent
extremal = run_path(str(HERE / "verify-dense-block.py"))["extremal"]
separation_cap = run_path(str(HERE / "verify-minimal-k6.py"))["separation_cap"]


def check_layers(n, degree, induced_cap):
    """Check the separators between the middle and the other seven core labels."""
    floor = induced_cap(n) + 1
    start, end, core = 2, 1, 8
    layers = [1] * 5
    rounds = []
    while core + start + end + sum(layers) <= n:
        bounds_before = layers.copy()
        checked = []
        for i in range(len(layers)):
            left = start + sum(layers[:i])
            right = core - 1 + end + sum(layers[i + 1:])
            minimum = layers[i] + 1
            for separator in range(minimum, n - left - right + 1):
                row = separation_cap(n, degree, separator, induced_cap, left, right, separator)
                maximum = row["maximizing_row"]
                checked.append({"layer": i + 1, "left_minimum": left, "right_minimum": right,
                                "order_of_separator": separator, **row})
                if maximum and maximum[-1] >= floor:
                    break
                layers[i] = separator  # |L_i| + 1 > separator
                if core + start + end + sum(layers) > n:
                    break
            else:
                rounds.append(checked)
                return {"rounds": rounds, "last_layer_lower_bounds": layers,
                        "excluded_by_separator": i + 1}
            if core + start + end + sum(layers) > n:
                break
        rounds.append(checked)
        assert layers != bounds_before, (n, layers)
    return {"rounds": rounds, "last_layer_lower_bounds": layers,
            "required_vertices": core + start + end + sum(layers)}


def check_orders(density, prior):
    def induced_cap(order):
        if order < 20:
            return extremal(order)
        return density[str(order)]["edge_cap"]

    records = {}
    orders = sorted(map(int, prior["hereditary_budgets"]))
    assert orders == [29, 30, *range(32, 42)]
    for n in orders:
        degree = density[str(n)]["minimum_degree_of_minimal_counterexample"]
        assert degree >= 9
        floor = induced_cap(n) + 1
        cut = max(5 * (degree - 4), floor - induced_cap(n - 5) - 10)
        slack = n - 5 - cut
        # No length-four ear: |Z| >= (degree - 2)|D|.
        assert degree - 4 >= 2 and slack < 2 * (degree - 5)
        one_double_empty_cap = slack + 3
        can_have_one_double = slack >= degree - 5
        if can_have_one_double:
            assert one_double_empty_cap <= degree - 1
            if one_double_empty_cap == degree - 1:
                assert degree - 2 >= 6
        if slack >= 0:
            assert 1 + slack < degree - 1 and 5 * degree > n - 5
        records[n] = {
            "minimum_degree": degree,
            "minimum_required_edges": floor,
            "k5_cut_floor": cut,
            "exterior_vertices": n - 5,
            "exterior_minus_cut_floor": slack,
            "one_double_requires_additional_count": can_have_one_double,
            "one_double_empty_cap": one_double_empty_cap if can_have_one_double else None,
            "ear4_layers": check_layers(n, degree, induced_cap),
            "incident_floor_for_ten_vertices": floor - induced_cap(max(20, n - 10)),
            "incident_floor_for_eleven_vertices": floor - induced_cap(max(20, n - 11)),
        }
    assert [n for n, record in records.items()
            if record["one_double_requires_additional_count"]] == [40, 41]
    return records


def replay_ears(budgets):
    request = "".join(f"{n} {row['minimum_degree']} {row['incident_floor_for_ten_vertices']} "
                      f"{row['incident_floor_for_eleven_vertices']}\n" for n, row in budgets.items())
    with TemporaryDirectory(prefix="erdos556-k5-") as directory:
        executable = Path(directory) / "k5-ears"
        run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-Wall", "-Wextra", "-pedantic",
             str(HERE / "verify-minimal-k5-ears.cpp"), "-o", str(executable)], check=True)
        lines = check_output([str(executable)], input=request, text=True).splitlines()
    tests = {length: {"attachment_cap_histogram": {}, "order_checks": {}, "attachment_lifts": {}}
             for length in (4, 5, 6)}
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
        else:
            assert tag == "lifts"
            n, bases, checked, allowed, missing_labels, singleton_excess = values
            entry["attachment_lifts"][n] = {"base_comparisons": bases, "checked_profiles": checked,
                                            "allowed_profiles": allowed,
                                            "excluded_by_missing_label": missing_labels,
                                            "excluded_by_singleton_demand": singleton_excess}
    for length, entry in tests.items():
        count = sum(entry["attachment_cap_histogram"].values())
        entry["core_count_after_chord_screen"] = count
        assert count > 0 and set(entry["order_checks"]) == set(budgets)
        assert all(sum(row.values()) == count for row in entry["order_checks"].values())
        if length == 4:
            assert not entry["attachment_lifts"]
            continue
        for n, row in entry["order_checks"].items():
            lift = entry["attachment_lifts"].get(n)
            assert row["remaining"] == (lift["base_comparisons"] if lift else 0)
            if lift:
                assert lift["base_comparisons"] == (lift["excluded_by_missing_label"]
                                                    + lift["excluded_by_singleton_demand"])
    return tests


def main():
    prior = json.loads((HERE / "minimal-k6-certificate.json").read_bytes())
    density = json.loads((HERE / "block40-41-pivot-certificate.json").read_bytes())
    assert prior["k6_excluded_in_minimal_graph"] and prior["remaining_minimal_clique_numbers"] == [3, 4, 5]
    budgets = check_orders(density["conditional_hereditary_reduction"], prior)
    print(json.dumps({"schema_version": "episteme.research.erdos-556-c11-minimal-k5.v1",
                      "k5_excluded_in_minimal_graph": True,
                      "remaining_minimal_clique_numbers": [3, 4],
                      "ear_census": replay_ears(budgets), "hereditary_budgets": budgets},
                     ensure_ascii=False, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
