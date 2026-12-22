#!/usr/bin/env python3
"""Replay the K4 ear cases and the hereditary separator checks."""

from pathlib import Path
from runpy import run_path
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import json
import os

HERE = Path(__file__).resolve().parent
extremal = run_path(str(HERE / "verify-dense-block.py"))["extremal"]
separation_cap = run_path(str(HERE / "verify-minimal-k6.py"))["separation_cap"]


def check_layers(n, degree, induced_cap, core, length, start):
    """Exclude all sizes for the layers before an attachment away from the middle."""
    floor = induced_cap(n) + 1
    end = 4
    layers = [1] * length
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
        assert layers != bounds_before, (n, core, layers)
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
        exterior = n - 4
        cut = max(4 * (degree - 3), floor - induced_cap(exterior) - 6)
        slack = exterior - cut
        assert degree - 3 > 1 and slack < 2 * (degree - 3)
        one_double = slack >= degree - 3
        if one_double:
            # Once the unique double vertex is fixed, its zero-profile
            # component can be entered within six steps of the first zero.
            assert slack + 2 - (degree - 2) <= 5
        if slack >= 0:
            assert slack - (degree - 1) <= 2
        if exterior >= 4 * degree:
            assert exterior < 4 * degree + 2
            assert 3 * 4 + exterior - 3 * degree < cut

        separator = separation_cap(n, degree, 4, induced_cap)
        assert separator["maximizing_row"][-1] < floor
        layers = {}
        for ear, core, length, lost_degree in ((4, 7, 5, 6), (5, 8, 4, 5), (6, 9, 3, 3)):
            layers[ear] = check_layers(n, degree, induced_cap, core, length, degree - lost_degree)
        records[n] = {
            "minimum_degree": degree,
            "minimum_required_edges": floor,
            "k4_cut_floor": cut,
            "exterior_vertices": exterior,
            "exterior_minus_cut_floor": slack,
            "one_double_requires_component_check": one_double,
            "maximum_zeros_with_one_double": slack + 2 if one_double else None,
            "separator_order_at_most_four": separator,
            "layer_checks": layers,
            "incident_floors": {size: floor - induced_cap(max(20, n - size)) for size in (9, 10, 11)},
        }
    return records


def replay_ears(budgets):
    request = "".join(f"{n} {row['minimum_degree']} " +
                      " ".join(str(value) for value in row["incident_floors"].values()) + "\n"
                      for n, row in budgets.items())
    with TemporaryDirectory(prefix="erdos556-k4-") as directory:
        executable = Path(directory) / "k4-ears"
        run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-Wall", "-Wextra", "-pedantic",
             str(HERE / "verify-minimal-k4-ears.cpp"), "-o", str(executable)], check=True)
        lines = check_output([str(executable)], input=request, text=True).splitlines()
    tests = {length: {"attachment_cap_histogram": {}, "order_checks": {}, "attachment_lifts": {}}
             for length in (4, 5, 6, 7)}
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
            n, bases, checked, allowed, missing, singleton, recombined, layers, checked2, allowed2 = values
            entry["attachment_lifts"][n] = {
                "base_comparisons": bases, "checked_profiles": checked, "allowed_profiles": allowed,
                "excluded_by_missing_label": missing, "excluded_by_singleton_demand": singleton,
                "excluded_by_recomputed_bounds": recombined, "remaining_layer_cases": layers,
                "second_profiles_checked": checked2, "second_profiles_allowed": allowed2,
            }
    for length, entry in tests.items():
        count = sum(entry["attachment_cap_histogram"].values())
        entry["core_count_after_chord_screen"] = count
        assert count > 0 and set(entry["order_checks"]) == set(budgets)
        assert all(sum(row.values()) == count for row in entry["order_checks"].values())
        if length < 6:
            assert not entry["attachment_lifts"]
            continue
        for n, row in entry["order_checks"].items():
            lift = entry["attachment_lifts"].get(n)
            assert row["remaining"] == (lift["base_comparisons"] if lift else 0)
            if not lift:
                continue
            assert lift["base_comparisons"] == sum(lift[key] for key in (
                "excluded_by_missing_label", "excluded_by_singleton_demand",
                "excluded_by_recomputed_bounds", "remaining_layer_cases"))
            if length == 7:
                assert not lift["remaining_layer_cases"] and not lift["second_profiles_checked"]
            else:
                assert lift["second_profiles_checked"] == 512 * lift["remaining_layer_cases"]

    return tests


def main():
    prior = json.loads((HERE / "minimal-k5-certificate.json").read_bytes())
    density = json.loads((HERE / "block40-41-pivot-certificate.json").read_bytes())
    assert prior["k5_excluded_in_minimal_graph"] and prior["remaining_minimal_clique_numbers"] == [3, 4]
    budgets = check_orders(density["conditional_hereditary_reduction"], prior)
    print(json.dumps({"schema_version": "episteme.research.erdos-556-c11-minimal-k4.v1",
                      "k4_excluded_in_minimal_graph": True,
                      "remaining_minimal_clique_numbers": [3],
                      "ear_census": replay_ears(budgets), "hereditary_budgets": budgets},
                     ensure_ascii=False, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
