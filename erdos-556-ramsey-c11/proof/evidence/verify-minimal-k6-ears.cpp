// Finite attachment tests for the two ten-vertex K6 ear kernels.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
constexpr int clique_size = 6;
constexpr int core_size = 10;
constexpr int clique_mask = (1 << clique_size) - 1;
constexpr int core_mask = (1 << core_size) - 1;
constexpr int middle = 7;
constexpr int added = 9;

using Graph = std::array<int, core_size + 3>;
using Weights = std::array<int, core_size>;
using Spectrum = std::array<std::array<int, core_size>, core_size>;
using Labels = std::array<int, clique_size>;

int size(int mask) { return std::popcount(static_cast<unsigned>(mask)); }
int first(int mask) { return std::countr_zero(static_cast<unsigned>(mask)); }

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

void join(Graph& graph, int u, int v) {
    graph[u] |= 1 << v;
    graph[v] |= 1 << u;
}

void attach(Graph& graph, int vertex, int labels) {
    for (int mask = labels; mask; mask &= mask - 1) join(graph, vertex, first(mask));
}

bool has_k7(const Graph& graph) {
    int outside = core_mask ^ clique_mask;
    for (int chosen = outside; chosen; chosen = (chosen - 1) & outside) {
        int common = clique_mask;
        bool clique = true;
        for (int pending = chosen; pending; pending &= pending - 1) {
            int vertex = first(pending);
            if (size(graph[vertex] & chosen) != size(chosen) - 1) {
                clique = false;
                break;
            }
            common &= graph[vertex];
        }
        if (clique && size(chosen) + size(common) >= 7) return true;
    }
    return false;
}

bool has_ear5(const Graph& graph, int order) {
    int outside = ((1 << order) - 1) ^ clique_mask;
    for (int u = clique_size; u < order; ++u) {
        int labels = graph[u] & clique_mask;
        if (!labels) continue;
        for (int next = graph[u] & outside; next; next &= next - 1) {
            int v = first(next);
            for (int second = graph[v] & outside & ~(1 << u); second; second &= second - 1) {
                int w = first(second);
                for (int last = graph[w] & outside & ~((1 << u) | (1 << v)); last; last &= last - 1) {
                    int other = graph[first(last)] & clique_mask;
                    if (other && size(labels | other) > 1) return true;
                }
            }
        }
    }
    return false;
}

bool extension_has_ear5(Graph graph, int left, int right, int distance) {
    attach(graph, core_size, left);
    if (distance) attach(graph, core_size + distance, right);
    for (int i = core_size; i < core_size + distance; ++i) join(graph, i, i + 1);
    return has_ear5(graph, core_size + distance + 1);
}

Spectrum path_spectra(const Graph& graph) {
    Spectrum result{};
    for (int start = 0; start < core_size; ++start) {
        std::array<int, 1 << core_size> endpoints{};
        endpoints[1 << start] = 1 << start;
        for (int used = 1 << start; used <= core_mask; ++used) {
            if (!endpoints[used]) continue;
            int next = 0;
            int length = size(used) - 1;
            for (int ends = endpoints[used]; ends; ends &= ends - 1) {
                int end = first(ends);
                result[start][end] |= 1 << length;
                next |= graph[end];
            }
            for (next &= core_mask ^ used; next; next &= next - 1) {
                int bit = next & -next;
                endpoints[used | bit] |= bit;
            }
        }
    }
    return result;
}

bool can_join(const Graph& graph, const Spectrum& spectrum, bool forbid_ear5,
              int left, int right, int distance) {
    if (!distance) right = left;
    for (int p = left; p; p &= p - 1)
        for (int q = right; q; q &= q - 1)
            if (spectrum[first(p)][first(q)] & (1 << (9 - distance))) return false;
    return !forbid_ear5 || !extension_has_ear5(graph, left, right, distance);
}

int max_separated_weight(const Weights& separated, const Weights& weight, int available) {
    if (!available) return 0;
    int label = first(available);
    int rest = available & (available - 1);
    return std::max(max_separated_weight(separated, weight, rest),
                    weight[label] + max_separated_weight(separated, weight, rest & separated[label]));
}

struct Budget {
    int order, degree, exterior, incident_floor;
};
struct Counts {
    int edges = 0, neighborhoods = 0, deficit = 0, middle_only = 0;
};
struct Census {
    std::map<int, int> profile_caps;
    std::map<int, Counts> by_order;
};

void test_core(const Graph& graph, bool forbid_ear5, int added_marks,
               const std::vector<Budget>& budgets, Census& census) {
    if (has_k7(graph) || (forbid_ear5 && has_ear5(graph, core_size))) return;
    Spectrum spectrum = path_spectra(graph);
    Weights compatible{};
    for (int u = 0; u < core_size; ++u)
        for (int v = u + 1; v < core_size; ++v)
            if (can_join(graph, spectrum, forbid_ear5, (1 << u) | (1 << v), 0, 0)) {
                compatible[u] |= 1 << v;
                compatible[v] |= 1 << u;
            }
    std::vector<int> profiles;
    Weights cap_at_label{};
    int cap = 0;
    for (int p = 1; p <= core_mask; ++p) {
        bool valid = true;
        for (int pending = p; pending; pending &= pending - 1) {
            int v = first(pending);
            if (p & ~(compatible[v] | (1 << v))) {
                valid = false;
                break;
            }
        }
        if (!valid || (forbid_ear5 && extension_has_ear5(graph, p, 0, 0))) continue;
        profiles.push_back(p);
        cap = std::max(cap, size(p));
        for (int pending = p; pending; pending &= pending - 1) {
            auto& current = cap_at_label[first(pending)];
            current = std::max(current, size(p));
        }
    }
    ++census.profile_caps[cap];
    int twice_edges = 0;
    for (int label = 0; label < core_size; ++label) twice_edges += size(graph[label]);
    int internal = twice_edges / 2;

    Weights separated{};
    std::vector<int> neighbor_caps;
    bool computed_pairs = false;
    for (const auto& budget : budgets) {
        auto& counts = census.by_order[budget.order];
        int edge_cap = internal + cap * budget.exterior;
        if (edge_cap < budget.incident_floor) {
            ++counts.edges;
            continue;
        }
        if (!computed_pairs) {
            for (int u = 0; u < core_size; ++u)
                for (int v = u + 1; v < core_size; ++v) {
                    int a = 1 << u, b = 1 << v;
                    if ((compatible[u] & b) ||
                        can_join(graph, spectrum, forbid_ear5, a, b, 1) ||
                        can_join(graph, spectrum, forbid_ear5, a, b, 2)) continue;
                    separated[u] |= b;
                    separated[v] |= a;
                }
            computed_pairs = true;
        }
        int required = 0;
        Weights neighborhood{};
        bool missing_label = false;
        for (int i = 0; i < core_size; ++i)
            if (size(graph[i]) < budget.degree) {
                required |= 1 << i;
                neighborhood[i] = budget.degree + 1 - cap_at_label[i];
                missing_label = missing_label || cap_at_label[i] == 0;
            }
        if (missing_label || max_separated_weight(separated, neighborhood, required) > budget.exterior) {
            ++counts.neighborhoods;
            continue;
        }
        if (neighbor_caps.empty()) {
            for (int p : profiles) {
                int limit = 0;
                for (int q : profiles)
                    if (size(q) > limit && can_join(graph, spectrum, forbid_ear5, p, q, 1))
                        limit = size(q);
                neighbor_caps.push_back(limit);
            }
        }
        Weights deficit{};
        deficit.fill(1 << 20);
        for (std::size_t j = 0; j < profiles.size(); ++j) {
            int profile_size = size(profiles[j]);
            int loss = cap - profile_size +
                       std::max(0, budget.degree - profile_size) * (cap - neighbor_caps[j]);
            for (int pending = profiles[j]; pending; pending &= pending - 1) {
                auto& current = deficit[first(pending)];
                current = std::min(current, loss);
            }
        }
        if (edge_cap - max_separated_weight(separated, deficit, required) < budget.incident_floor) {
            ++counts.deficit;
            continue;
        }
        require(forbid_ear5 && added_marks == (1 << middle),
                "A remaining core is not an added vertex touching only the middle");
        ++counts.middle_only;
    }
}

void enumerate(int interior, const std::vector<Budget>& budgets, Census& census) {
    Labels labels{};
    int order = clique_size + interior;
    std::vector<std::pair<int, int>> chords;
    for (int u = clique_size; u < order; ++u)
        for (int v = u + 2; v < order; ++v) chords.emplace_back(u, v);

    auto visit = [&](auto& self, int index, int start) -> void {
        if (index < clique_size) {
            for (int mask = start; mask < (1 << interior); ++mask) {
                labels[index] = mask;
                self(self, index + 1, mask);
            }
            return;
        }
        Graph base{};
        for (int u = 0; u < clique_size; ++u) {
            for (int v = u + 1; v < clique_size; ++v) join(base, u, v);
            attach(base, u, labels[u] << clique_size);
        }
        int first_labels = base[clique_size] & clique_mask;
        int last_labels = base[order - 1] & clique_mask;
        if (!first_labels || !last_labels || size(first_labels | last_labels) < 2) return;
        for (int u = clique_size; u + 1 < order; ++u) join(base, u, u + 1);

        for (int choice = 0; choice < (1 << chords.size()); ++choice) {
            Graph graph = base;
            for (int pending = choice; pending; pending &= pending - 1) {
                auto [u, v] = chords[first(pending)];
                join(graph, u, v);
            }
            if (interior == 4) {
                test_core(graph, false, 0, budgets, census);
                continue;
            }
            for (int marks = 1 << middle; marks < (1 << order); ++marks) {
                if (!(marks & (1 << middle))) continue;
                Graph extended = graph;
                attach(extended, added, marks);
                test_core(extended, true, marks, budgets, census);
            }
        }
    };
    visit(visit, 0, 0);
}
} // namespace

int main() {
    std::vector<Budget> budgets;
    for (Budget row; std::cin >> row.order >> row.degree >> row.exterior >> row.incident_floor;)
        budgets.push_back(row);
    require(!budgets.empty(), "Missing hereditary budgets");
    for (int interior : {4, 3}) {
        Census census;
        enumerate(interior, budgets, census);
        for (const auto& [cap, count] : census.profile_caps)
            std::cout << "profiles " << interior + 1 << ' ' << cap << ' ' << count << '\n';
        for (const auto& [order, row] : census.by_order)
            std::cout << "order " << interior + 1 << ' ' << order << ' ' << row.edges << ' '
                      << row.neighborhoods << ' ' << row.deficit << ' ' << row.middle_only << '\n';
    }
}
