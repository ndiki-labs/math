#!/usr/bin/env python3
"""Replay the two K6 ear censuses and the hereditary separation budgets."""

from pathlib import Path
from runpy import run_path
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import json
import os

HERE = Path(__file__).resolve().parent
extremal = run_path(str(HERE / "verify-dense-block.py"))["extremal"]


def replay_ears(budgets):
    request = "".join(f"{n} {record['minimum_degree']} {n - 10} {record['core_incident_floor']}\n"
                      for n, record in budgets.items())
    with TemporaryDirectory(prefix="erdos556-k6-") as directory:
        executable = Path(directory) / "k6-ears"
        run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-Wall", "-Wextra", "-pedantic",
             str(HERE / "verify-minimal-k6-ears.cpp"), "-o", str(executable)], check=True)
        lines = check_output([str(executable)], input=request, text=True).splitlines()
    records = {length: {"attachment_cap_histogram": {}, "order_checks": {}} for length in (4, 5)}
    for line in lines:
        tag, *values = line.split()
        length, *values = map(int, values)
        entry = records[length]
        if tag == "profiles":
            cap, count = values
            entry["attachment_cap_histogram"][cap] = count
        else:
            assert tag == "order"
            n, edges, neighborhoods, deficit, only_middle = values
            entry["order_checks"][n] = {"excluded_by_incident_edges": edges,
                                        "excluded_by_neighborhood_size": neighborhoods,
                                        "excluded_by_attachment_deficit": deficit,
                                        "remaining_added_vertices_touch_only_middle": only_middle}
    for length, count in ((4, 84176), (5, 350347)):
        entry = records[length]
        assert sum(entry["attachment_cap_histogram"].values()) == count
        assert set(entry["order_checks"]) == set(budgets)
        assert all(sum(row.values()) == count for row in entry["order_checks"].values())
        entry["core_count"] = count
    assert not any(row["remaining_added_vertices_touch_only_middle"] for row in records[5]["order_checks"].values())
    assert sum(row["remaining_added_vertices_touch_only_middle"] for row in records[4]["order_checks"].values()) == 1253
    return records


def separation_cap(n, degree, upper_s, induced_cap, left=1, right=1, lower_s=0):
    """Largest total bound on the two proper subgraphs across such a separator."""
    records = []
    for separator in range(lower_s, upper_s + 1):
        a_min = max(left, degree + 1 - separator)
        b_min = max(right, degree + 1 - separator)
        for a in range(a_min, n - separator - b_min + 1):
            b = n - separator - a
            bound = induced_cap(a + separator) + induced_cap(b + separator)
            records.append([separator, a, b, bound])
    return {"tested_sizes": len(records),
            "maximizing_row": max(records, key=lambda row: row[-1], default=None)}


def hereditary_checks(hereditary, orders):
    def induced_cap(order):
        if order < 20:
            return extremal(order)
        return hereditary[str(order)]["edge_cap"]

    budgets = {}
    for n in orders:
        degree = hereditary[str(n)]["minimum_degree_of_minimal_counterexample"]
        floor = induced_cap(n) + 1
        outside = n - 6
        cut_floor = max(6 * (degree - 5), floor - induced_cap(outside) - 15)
        # In the no-short-ear branch, at least delta-2 empty profiles are
        # needed per double profile, so there can be no double profile.
        assert degree - 5 >= 4 and outside - (degree - 6) < cut_floor
        empty_cap = outside - cut_floor
        if empty_cap >= 0:
            assert degree - 5 > 0 and degree - 1 > 1 + empty_cap
            assert 6 * degree > outside

        # First force five-connectivity.  For the later BFS separators,
        # the two exclusive sides include the other layers and the core.
        small = separation_cap(n, degree, 4, induced_cap)
        layers = {
            i: separation_cap(n, degree, upper, induced_cap,
                              left=1 + 4 * (i - 1), right=9 + 4 * (5 - i), lower_s=5)
            for i, upper in ((3, 7), (4, 9), (5, 7))
        }
        for row in (small, *layers.values()):
            if row["maximizing_row"]:
                assert row["maximizing_row"][-1] < floor, (n, row)
        required_exterior = 1 + 4 + 4 + 7 + 9 + 7 + 1
        assert required_exterior == 33 and n - 9 < required_exterior

        budgets[n] = {"minimum_degree": degree, "minimum_required_edges": floor,
                      "k6_cut_floor": cut_floor, "k6_exterior_vertices": outside,
                      "maximum_empty_profiles_if_no_ear4_or_ear5": max(0, empty_cap),
                      "core_incident_floor": floor - induced_cap(max(20, n - 10)),
                      "separator_order_at_most_four": small,
                      "middle_layer_separator_checks": layers,
                      "required_exterior_vertices_from_middle_layers": required_exterior}
    assert [n for n, row in budgets.items() if row["k6_cut_floor"] <= row["k6_exterior_vertices"]] == [40, 41]
    return budgets


def main():
    prior = json.loads((HERE / "minimal-k7-certificate.json").read_bytes())
    density = json.loads((HERE / "block40-41-pivot-certificate.json").read_bytes())
    orders = sorted(map(int, prior["per_order_budgets"]))
    assert orders == [29, 30, *range(32, 42)]
    assert prior["remaining_minimal_clique_numbers"] == [3, 4, 5, 6]
    budgets = hereditary_checks(density["conditional_hereditary_reduction"], orders)
    print(json.dumps({"schema_version": "episteme.research.erdos-556-c11-minimal-k6.v1",
                      "k6_excluded_in_minimal_graph": True,
                      "remaining_minimal_clique_numbers": [3, 4, 5],
                      "ear_census": replay_ears(budgets), "hereditary_budgets": budgets},
                     ensure_ascii=False, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
