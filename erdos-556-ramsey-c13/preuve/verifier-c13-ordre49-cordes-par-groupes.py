"""Plafonner les cordes après fixation des contacts au triangle."""

from functools import cache
from itertools import product
import json
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
ANCHOR = run_path(str(ROOT / "verifier-c13-ordre49-ancre-commune.py"))
JOINT, ENGINE, BASE = ANCHOR["JOINT"], ANCHOR["ENGINE"], ANCHOR["BASE"]
pair_caps = ANCHOR["pair_caps"]


@cache
def chord_ceiling(length, a, c, left, right, contacts, ceiling, target):
    if a < 0:
        return 0
    options = ENGINE["chord_options"](length, a, c)

    edges, _, paths = ENGINE["motif_paths"](length, a, c, left, right, None, contacts)
    assert not any(paths[i][j] & (1 << 12) for i,j in edges)
    remaining = tuple((i,j) for i,j in options if not paths[i][j] & (1 << 12))
    bound = len(remaining) + 1
    if bound <= target:
        return min(bound, ceiling)

    # Chaque groupe de cordes deux à deux incompatibles apporte au plus
    # une arête. On construit une partition gloutonne des cordes possibles.
    conflict = {edge: set() for edge in remaining}
    for i, first in enumerate(remaining[:-1]):
        _, _, updated = ENGINE["motif_paths"](length, a, c, left, right, first, contacts)
        for second in remaining[i+1:]:
            if updated[second[0]][second[1]] & (1 << 12):
                conflict[first].add(second)
                conflict[second].add(first)
    unseen = set(remaining)
    groups = 0
    while unseen:
        available = set(unseen)
        while available:
            edge = max(sorted(available), key=lambda option: len(conflict[option] & available))
            unseen.remove(edge)
            available &= conflict[edge]
        groups += 1
    if groups + 1 <= target:
        return min(groups + 1, ceiling)

    # Une coloration gloutonne du graphe complémentaire fournit une
    # autre partition en groupes incompatibles.
    compatible = {edge: set(remaining) - conflict[edge] - {edge} for edge in remaining}
    color = {}
    left_to_color = set(remaining)
    while left_to_color:
        def rank(edge):
            distinct = {color[c] for c in compatible[edge] if c in color}
            return len(distinct), len(compatible[edge] & left_to_color), edge

        edge = max(left_to_color, key=rank)
        used = {color[c] for c in compatible[edge] if c in color}
        color[edge] = next(k for k in range(len(used) + 1) if k not in used)
        left_to_color.remove(edge)
    return min(groups + 1, max(color.values(), default=-1) + 2, ceiling)


@cache
def anchored_cap(length, a, c, left, right, n, marks, low, high, floor, chords, initial, depth, credits):
    base = 3 + length
    terminals = len(left) + len(right)
    cap = pair_caps(length, a, c, left, right)
    incidence = ENGINE["ear_incidence"]
    remainder_budget = ENGINE["remainder_budget"]
    refine = ENGINE["refine_chords"]
    options = tuple((x, label)
                    for x, label in product(range(1, length), range(length + 1, length + 4))
                    if incidence(length, a, c, left, right, contact=((x, label),)) >= 0)

    def remainder(limits):
        return remainder_budget(n, marks, low, high, limits, credits)

    def visit(known, cursor, limits):
        other = remainder(limits)
        target = floor - 1 - (base + terminals + len(known) + other)
        total_chords = chord_ceiling(length, a, c, left, right, known, chords, target)
        exact = base + terminals + len(known) + total_chords + other
        if exact >= floor:
            exact = refine(length, a, c, left, right, base + terminals + len(known),
                           total_chords, other, remainder, floor, contacts=known)
            if exact is None:
                return None
        best = exact
        for j in range(cursor, len(options)):
            contacts = (*known, options[j])
            whole_incidence = incidence(length, a, c, left, right, contact=contacts,
                                        allowed=frozenset((*contacts, *options[j+1:])))
            if whole_incidence < 0:
                continue
            limits = pair_caps(length, a, c, left, right, contact=contacts)
            if limits is None:
                continue
            contact_bound = min(initial, base + whole_incidence)
            rest_bound = remainder(limits)
            bound = contact_bound + total_chords + rest_bound
            if bound >= floor:
                target = floor - 1 - contact_bound - rest_bound
                branch_chords = chord_ceiling(length, a, c, left, right, contacts, total_chords, target)
                bound = contact_bound + branch_chords + rest_bound
            if bound >= floor:
                if len(contacts) == depth:
                    return None
                bound = visit(contacts, j + 1, limits)
                if bound is None:
                    return None
            best = max(best, bound)
        return best

    return visit((), 0, cap)


def verify():
    mark = 0
    ENGINE.update(pair_caps=pair_caps, bound_cleaned_sides=ANCHOR["clean_bound"],
                  cap_from_common_neighbours=ANCHOR["common_neighbours"],
                  remainder_budget=ANCHOR["remainder"],
                  COMMON_NEIGHBOURS=True, CHECK_SQUARE=True, CURRENT_MARKS=mark)
    JOINT["couple_chords"].__globals__["pair_caps"] = pair_caps
    profile = BASE["configure"](3)
    JOINT["couple_chords"](profile)
    profile_context = profile.__globals__
    profile_context["anchored_cap"] = anchored_cap
    chord_model = profile_context["CHORDS"]

    def offsets_up_to_reversal(skip):
        return [(a, c) for a, c in chord_model["offsets"](skip) if a <= c]

    profile_context["CHORDS"] = {**chord_model, "offsets": offsets_up_to_reversal}
    ceiling = profile(49, 11, mark, 392, depth=11, mark_credits=True)
    original = json.loads((ROOT / "certificat-c13-ordre49-ancre-commune.json").read_bytes())
    profile_zero, = original["residual"]
    assert (profile_zero["length"],profile_zero["marked"]) == (11,0)
    excluded = [dict(**profile_zero, ceiling=ceiling)] if ceiling is not None else []
    residual = [] if excluded else [profile_zero]
    return dict(authored_by="EPISTEME", order=49, clique=3, floor=392,
                excluded=excluded, residual=residual)


if __name__ == "__main__":
    print(json.dumps(verify(), ensure_ascii=False, indent=2))
