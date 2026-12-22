// Exact attachment tests for Triangle ears, using the K4 path-spectrum method.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int clique_size = 3;
constexpr int clique_mask = (1 << clique_size) - 1;
constexpr int middle = 6;
using Graph = std::array<int, 15>;
using Weights = std::array<int, 12>;
using Spectrum = std::array<std::array<int, 12>, 12>;

enum class AbsentEars { none = 0, eight = 8, seven_to_eight = 7, six_to_eight = 6, five_to_eight = 5 };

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

bool has_k4(const Graph& graph, int order) {
    int vertices = (1 << order) - 1;
    for (int u = 0; u < order; ++u) {
        int higher = vertices & ~((1 << (u + 1)) - 1);
        for (int edges = graph[u] & higher; edges; edges &= edges - 1) {
            int v = first(edges);
            int common = graph[u] & graph[v] & vertices & ~((1 << (v + 1)) - 1);
            for (int candidates = common; candidates; candidates &= candidates - 1)
                if (graph[first(candidates)] & common) return true;
        }
    }
    return false;
}

bool has_forbidden_ear(const Graph& graph, int order, AbsentEars absent) {
    if (absent == AbsentEars::none) return false;
    int outside = ((1 << order) - 1) ^ clique_mask;
    auto extends = [&](auto& self, int labels, int end, int used, int length) -> bool {
        int other = graph[end] & clique_mask;
        if (length >= static_cast<int>(absent) && other && size(labels | other) > 1) return true;
        if (length == 8) return false;
        for (int p = graph[end] & outside & ~used; p; p &= p - 1) {
            int next = first(p);
            if (self(self, labels, next, used | (1 << next), length + 1)) return true;
        }
        return false;
    };
    for (int u = clique_size; u < order; ++u)
        if ((graph[u] & clique_mask) && extends(extends, graph[u] & clique_mask, u, 1 << u, 2))
            return true;
    return false;
}

template<int order>
Spectrum path_spectra(const Graph& graph) {
    constexpr int core_mask = (1 << order) - 1;
    Spectrum result{};
    for (int start = 0; start < order; ++start) {
        std::array<int, 1 << order> endpoints{};
        endpoints[1 << start] = 1 << start;
        for (int used = 1 << start; used <= core_mask; ++used) {
            if (!endpoints[used]) continue;
            int next = 0;
            int length = size(used) - 1;
            for (int ends = endpoints[used]; ends; ends &= ends - 1) {
                int end = first(ends);
                if (length >= 7) result[start][end] |= 1 << length;
                next |= graph[end];
            }
            for (next &= core_mask ^ used; next; next &= next - 1)
                endpoints[used | (next & -next)] |= next & -next;
        }
    }
    return result;
}

int max_separated_weight(const Weights& separated, const Weights& weight, int available) {
    if (!available) return 0;
    int label = first(available);
    int rest = available & (available - 1);
    return std::max(max_separated_weight(separated, weight, rest),
                    weight[label] + max_separated_weight(separated, weight, rest & separated[label]));
}

struct Budget {
    int order, degree;
    std::array<int, 5> incident_floor;
};
struct Counts {
    int edges = 0, neighborhoods = 0, deficit = 0, remaining = 0;
};
struct LiftCounts {
    int bases = 0, checked = 0, allowed = 0, missing_labels = 0, singleton_excess = 0;
    int recombined = 0, pair_deficit = 0, empty_neighbors = 0, checked_pairs = 0, allowed_pairs = 0;
};
struct Census {
    long long screened = 0;
    std::map<int, int> profile_caps;
    std::map<int, Counts> by_order;
    std::map<int, LiftCounts> lifts;
    std::set<std::pair<Graph, int>> checked_extensions;
    std::set<std::pair<Graph, int>> checked_layers;
    std::map<int, int> repeated_lifts;
    std::map<int, int> extra_checks;
    std::map<std::array<int, 5>, int> layer_profiles;
};

template<int order>
class AttachmentTests {
    static constexpr int core_mask = (1 << order) - 1;
    const Graph& graph;
    const AbsentEars absent;
    const Spectrum spectrum;
    Weights compatible{}, cap_at_label{}, separated{};
    std::vector<int> profiles, neighbor_caps;
    int cap = 0, internal = 0;
    bool pair_tests_ready = false;

    bool can_join(int left, int right, int distance) const {
        if (!distance) right = left;
        for (int p = left; p; p &= p - 1)
            for (int q = right; q; q &= q - 1)
                if (spectrum[first(p)][first(q)] & (1 << (9 - distance))) return false;
        if (absent == AbsentEars::none) return true;
        Graph extended = graph;
        attach(extended, order, left);
        if (distance) attach(extended, order + distance, right);
        for (int i = order; i < order + distance; ++i) join(extended, i, i + 1);
        return !has_forbidden_ear(extended, order + distance + 1, absent);
    }

    void prepare_pair_tests() {
        if (pair_tests_ready) return;
        for (int u = 0; u < order; ++u)
            for (int v = u + 1; v < order; ++v) {
                int a = 1 << u, b = 1 << v;
                if ((compatible[u] & b) || can_join(a, b, 1) || can_join(a, b, 2)) continue;
                separated[u] |= b;
                separated[v] |= a;
            }
        pair_tests_ready = true;
    }

public:
    AttachmentTests(const Graph& core, AbsentEars forbidden)
        : graph(core), absent(forbidden), spectrum(path_spectra<order>(graph)) {}

    bool contains_c11() const {
        if constexpr (order < 11) return false;
        for (int u = 0; u < order; ++u)
            for (int v = graph[u]; v; v &= v - 1)
                if (spectrum[u][first(v)] & (1 << 10)) return true;
        return false;
    }

    int compute_profiles(const std::vector<bool>* lift = nullptr) {
        for (int u = 0; u < order; ++u)
            for (int v = u + 1; v < order; ++v)
                if (can_join((1 << u) | (1 << v), 0, 0)) {
                    compatible[u] |= 1 << v;
                    compatible[v] |= 1 << u;
                }
        for (int p = 1; p <= core_mask; ++p) {
            if (lift && !(*lift)[p]) continue;
            bool valid = true;
            for (int remaining = p; remaining; remaining &= remaining - 1) {
                int v = first(remaining);
                if (p & ~(compatible[v] | (1 << v))) {
                    valid = false;
                    break;
                }
            }
            if (!valid || (absent != AbsentEars::none && !can_join(p, 0, 0))) continue;
            profiles.push_back(p);
            cap = std::max(cap, size(p));
            for (int remaining = p; remaining; remaining &= remaining - 1) {
                auto& current = cap_at_label[first(remaining)];
                current = std::max(current, size(p));
            }
        }
        for (int i = 0; i < order; ++i) internal += size(graph[i]);
        internal /= 2;
        return cap;
    }

    bool survives(const Budget& budget, Counts& count, const Graph* maximum_core = nullptr, const std::vector<int>* edge_caps = nullptr) {
        int exterior = budget.order - order;
        int incident = budget.incident_floor[order - 8];
        int possible_internal = internal;
        if (maximum_core) {
            int degree_sum = 0;
            for (int i = 0; i < order; ++i) degree_sum += size((*maximum_core)[i]);
            possible_internal = degree_sum / 2;
        }
        int edge_cap = possible_internal + cap * exterior;
        if (edge_cap < incident) {
            ++count.edges;
            return false;
        }
        prepare_pair_tests();
        int required = 0;
        Weights neighborhood{};
        bool missing_label = false;
        for (int i = 0; i < order; ++i)
            if (size(maximum_core ? (*maximum_core)[i] : graph[i]) < budget.degree) {
                required |= 1 << i;
                neighborhood[i] = budget.degree + 1 - cap_at_label[i];
                missing_label = missing_label || cap_at_label[i] == 0;
            }
        if (missing_label || max_separated_weight(separated, neighborhood, required) > exterior) {
            ++count.neighborhoods;
            return false;
        }
        if (neighbor_caps.empty()) {
            for (int p : profiles) {
                int limit = 0;
                for (int q : profiles)
                    if (size(q) > limit && can_join(p, q, 1))
                        limit = size(q);
                neighbor_caps.push_back(limit);
            }
        }
        Weights deficit{};
        deficit.fill(1 << 20);
        for (std::size_t j = 0; j < profiles.size(); ++j) {
            int marks = size(profiles[j]);
            int loss = cap - marks + std::max(0, budget.degree - marks) * (cap - (edge_caps ? (*edge_caps)[profiles[j]] : neighbor_caps[j]));
            for (int remaining = profiles[j]; remaining; remaining &= remaining - 1) {
                auto& current = deficit[first(remaining)];
                current = std::min(current, loss);
            }
        }
        if (edge_cap - max_separated_weight(separated, deficit, required) < incident) {
            ++count.deficit;
            return false;
        }
        ++count.remaining;
        return true;
    }
};

void check_adjacent_profiles(const Graph& base, const Budget& budget,
                             const std::vector<bool>& allowed, LiftCounts& counts,
                             AttachmentTests<10>& recombined) {
    Weights label_caps{};
    std::vector<int> profiles;
    int cap = 0;
    for (int p = 1; p < 1024; ++p) {
        if (!allowed[p]) continue;
        profiles.push_back(p);
        cap = std::max(cap, size(p));
        for (int pending = p; pending; pending &= pending - 1) {
            auto& current = label_caps[first(pending)];
            current = std::max(current, size(p));
        }
    }
    std::vector<int> edge_caps(1024);
    for (std::size_t i = 0; i < profiles.size(); ++i)
        for (std::size_t j = i; j < profiles.size(); ++j) {
            ++counts.checked_pairs;
            int left = profiles[i], right = profiles[j];
            Graph graph = base;
            attach(graph, 10, left);
            attach(graph, 11, right);
            join(graph, 10, 11);
            if (has_k4(graph, 12)) continue;
            AttachmentTests<12> tests(graph, AbsentEars::none);
            if (tests.contains_c11()) continue;
            tests.compute_profiles();
            Counts row;
            if (!tests.survives(budget, row)) continue;
            ++counts.allowed_pairs;
            edge_caps[left] = std::max(edge_caps[left], size(right));
            edge_caps[right] = std::max(edge_caps[right], size(left));
        }
    Counts row;
    if (!recombined.survives(budget, row, nullptr, &edge_caps)) {
        ++counts.pair_deficit;
        return;
    }
    int edges = 0;
    for (int label = 0; label < 10; ++label) edges += size(base[label]);
    edges /= 2;
    int exterior = budget.order - 10;
    int floor = budget.incident_floor[2];
    require(edges + (cap - 1) * exterior < floor,
            "No maximum-size profile is forced by the incident floor");
    for (int p : profiles) {
        if (size(p) != cap) continue;
        require(!edge_caps[p], "A maximum-size profile admits a nonempty adjacent profile");
        int upper = edges + cap * (exterior - std::max(0, budget.degree - cap));
        int unavoidable_loss = 0;
        for (int label = 0; label < 10; ++label)
            unavoidable_loss = std::max(unavoidable_loss,
                std::max(0, budget.degree - size(base[label])) * (cap - label_caps[label]));
        require(upper - unavoidable_loss < floor,
                "The zero profiles and degree requirements leave an open length-eight case");
    }
    ++counts.empty_neighbors;
}

template<int order>
void show_no_attachment_extension(const Graph& base, AbsentEars absent, int labels,
                                  const Budget& budget, LiftCounts& counts) {
    constexpr int old_order = order - 1;
    Weights maximum_profile{};
    std::vector<bool> allowed(1 << old_order);
    ++counts.bases;
    for (int marks = 1; marks < (1 << old_order); ++marks) {
        if (!(marks & labels)) continue;
        ++counts.checked;
        Graph graph = base;
        attach(graph, old_order, marks);
        if (has_k4(graph, order) || has_forbidden_ear(graph, order, absent)) continue;
        AttachmentTests<order> tests(graph, absent);
        if (tests.contains_c11()) continue;
        tests.compute_profiles();
        Counts count;
        if (!tests.survives(budget, count)) continue;
        ++counts.allowed;
        allowed[marks] = true;
        for (int remaining = marks & labels; remaining; remaining &= remaining - 1) {
            auto& maximum = maximum_profile[first(remaining)];
            maximum = std::max(maximum, size(marks));
        }
    }
    int required_singletons = 0;
    for (int remaining = labels; remaining; remaining &= remaining - 1) {
        int label = first(remaining);
        int missing_degree = std::max(0, budget.degree - size(base[label]));
        if (missing_degree && !maximum_profile[label]) {
            ++counts.missing_labels;
            return;
        }
        if (maximum_profile[label] == 1) required_singletons += missing_degree;
    }
    if (required_singletons > budget.order - old_order) {
        ++counts.singleton_excess;
        return;
    }
    AttachmentTests<old_order> refined(base, absent);
    refined.compute_profiles(&allowed);
    Counts row;
    if (!refined.survives(budget, row)) {
        ++counts.recombined;
        return;
    }
    if constexpr (order == 11) {
        check_adjacent_profiles(base, budget, allowed, counts, refined);
    } else {
        require(false, "A length-seven ear survived the attachment tests");
    }
}

template<int order = 10>
std::vector<Budget> test_core(const Graph& graph, AbsentEars absent,
                              const std::vector<Budget>& budgets, Census& census) {
    if (has_k4(graph, order) || has_forbidden_ear(graph, order, absent)) return {};
    AttachmentTests<order> tests(graph, absent);
    ++census.profile_caps[tests.compute_profiles()];
    std::vector<Budget> survivors;
    for (const auto& budget : budgets)
        if (tests.survives(budget, census.by_order[budget.order])) survivors.push_back(budget);
    return survivors;
}

void enumerate_chords(const Graph& base, const std::vector<std::pair<int, int>>& chords,
                      AbsentEars absent, const std::vector<Budget>& budgets, Census& census) {
    constexpr int order = 10;
    auto visit = [&](auto& self, const Graph& graph, std::size_t index,
                     AttachmentTests<order>& tests, int profile_cap) -> void {
        if (index == chords.size()) {
            ++census.profile_caps[profile_cap];
            for (const auto& budget : budgets) {
                if (!tests.survives(budget, census.by_order[budget.order])) continue;
                if (absent == AbsentEars::eight) {
                    Graph without_neighbor = graph;
                    int marks = without_neighbor[9];
                    without_neighbor[9] = 0;
                    for (int p = marks; p; p &= p - 1) without_neighbor[first(p)] &= ~(1 << 9);
                    if (census.checked_extensions.emplace(without_neighbor, budget.order).second)
                        show_no_attachment_extension<10>(without_neighbor, absent, 511, budget,
                                                         census.lifts[budget.order]);
                    else
                        ++census.repeated_lifts[budget.order];
                } else {
                    show_no_attachment_extension<11>(graph, absent, 1023, budget,
                                                     census.lifts[budget.order]);
                }
            }
            return;
        }
        // Adding chords can only exclude profiles. The graph with all
        // pending chords bounds all final degrees and internal edges.
        Graph maximum_core = graph;
        for (std::size_t i = index; i < chords.size(); ++i)
            join(maximum_core, chords[i].first, chords[i].second);
        bool excluded = std::none_of(budgets.begin(), budgets.end(), [&](const Budget& budget) {
            Counts row;
            return tests.survives(budget, row, &maximum_core);
        });
        if (excluded) {
            census.screened += 1LL << (chords.size() - index);
            return;
        }
        self(self, graph, index + 1, tests, profile_cap);
        Graph with_chord = graph;
        join(with_chord, chords[index].first, chords[index].second);
        if (has_k4(with_chord, order) || has_forbidden_ear(with_chord, order, absent)) return;
        AttachmentTests<order> with_chord_tests(with_chord, absent);
        int cap = with_chord_tests.compute_profiles();
        self(self, with_chord, index + 1, with_chord_tests, cap);
    };
    if (has_k4(base, order) || has_forbidden_ear(base, order, absent)) return;
    AttachmentTests<order> initial(base, absent);
    int cap = initial.compute_profiles();
    visit(visit, base, 0, initial, cap);
}

void check_sixth_ear_layers(const Graph& base, int middle, const Budget& budget, Census& census) {
    if (!census.checked_layers.emplace(base, budget.order).second) return;
    int cap = 0;
    for (int marks = 1; marks < 256; ++marks) {
        if (marks & (1 << middle)) continue;
        Graph graph = base;
        attach(graph, 8, marks);
        if (has_k4(graph, 9) || has_forbidden_ear(graph, 9, AbsentEars::seven_to_eight)) continue;
        AttachmentTests<9> tests(graph, AbsentEars::seven_to_eight);
        tests.compute_profiles();
        Counts row;
        if (tests.survives(budget, row)) cap = std::max(cap, size(marks));
    }
    int internal = 0;
    int other_degree = 8;
    for (int label = 0; label < 8; ++label) {
        internal += size(base[label]);
        if (label != middle) other_degree = std::min(other_degree, size(base[label]));
    }
    ++census.layer_profiles[{budget.order, internal / 2, size(base[middle]), other_degree, cap}];
}

void enumerate(int interior, const std::vector<Budget>& budgets, Census& census,
               int shard, int shards) {
    std::array<int, clique_size> labels{};
    int multiset_index = 0;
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
        if (multiset_index++ % shards != shard) return;
        Graph base{};
        for (int u = 0; u < clique_size; ++u) {
            for (int v = u + 1; v < clique_size; ++v) join(base, u, v);
            attach(base, u, labels[u] << clique_size);
        }
        int first_labels = base[clique_size] & clique_mask;
        int last_labels = base[order - 1] & clique_mask;
        if (!first_labels || !last_labels || size(first_labels | last_labels) < 2) return;
        for (int u = clique_size; u + 1 < order; ++u) join(base, u, u + 1);
        if (interior == 7) {
            enumerate_chords(base, chords, AbsentEars::none, budgets, census);
            return;
        }
        if (interior == 6) {
            join(base, middle, 9);
            auto pending = chords;
            for (int u = 0; u < 9; ++u)
                if (u != middle) pending.emplace_back(u, 9);
            enumerate_chords(base, pending, AbsentEars::eight, budgets, census);
            return;
        }
        int distinguished = interior == 3 ? 4 : interior == 4 ? 5 : 5;
        auto absent = static_cast<AbsentEars>(interior + 2);
        for (int choice = 0; choice < (1 << chords.size()); ++choice) {
            Graph graph = base;
            for (int pending = choice; pending; pending &= pending - 1) {
                auto [u, v] = chords[first(pending)];
                join(graph, u, v);
            }
            if (has_forbidden_ear(graph, order, absent)) continue;
            for (int marks = 1; marks < (1 << order); ++marks) {
                if (!(marks & (1 << distinguished))) continue;
                Graph extended = graph;
                attach(extended, order, marks);
                if (has_forbidden_ear(extended, order + 1, absent)) continue;
                for (int further = 1 << order; further < (1 << (order + 1)); ++further) {
                    Graph enlarged = extended;
                    attach(enlarged, order + 1, further);
                    auto survivors = interior == 3
                        ? test_core<8>(enlarged, absent, budgets, census)
                        : interior == 4 ? test_core<9>(enlarged, absent, budgets, census)
                                        : test_core<10>(enlarged, absent, budgets, census);
                    for (const Budget& budget : survivors) {
                        if (interior == 3 && marks != (1 << distinguished)) {
                            // Add any further neighbor of the endpoint outside the core.
                            for (int third = 128; third < 256; ++third) {
                                ++census.extra_checks[budget.order];
                                Graph further_extended = enlarged;
                                attach(further_extended, 8, third);
                                Census trial;
                                require(test_core<9>(further_extended, absent, {budget}, trial).empty(),
                                        "A length-four middle has a non-singleton profile");
                            }
                            continue;
                        }
                        require(marks == (1 << distinguished) &&
                                !(further & ((1 << order) - 1) & ~(1 << distinguished)),
                                "A layer can attach away from the middle");
                        if (interior == 5) check_sixth_ear_layers(graph, distinguished, budget, census);
                    }
                }
            }
        }
    };
    visit(visit, 0, 0);
}
} // namespace

int main(int argc, char** argv) {
    require(argc == 4, "Expected short-or-long mode, shard index and shard count");
    bool long_ear = std::string(argv[1]) == "long";
    int shard = std::stoi(argv[2]), shards = std::stoi(argv[3]);
    require(shards > 0 && shard >= 0 && shard < shards, "Invalid shard");
    std::vector<Budget> budgets;
    for (Budget row; std::cin >> row.order >> row.degree;) {
        for (auto& floor : row.incident_floor) std::cin >> floor;
        require(static_cast<bool>(std::cin), "Missing hereditary incident floor");
        budgets.push_back(row);
    }
    require(!budgets.empty(), "Missing hereditary budgets");
    for (int interior : {3, 4, 5, 6, 7}) {
        if ((interior == 7) != long_ear) continue;
        Census census;
        enumerate(interior, budgets, census, shard, shards);
        std::cout << "screened " << interior + 1 << ' ' << census.screened << '\n';
        for (const auto& [cap, count] : census.profile_caps)
            std::cout << "profiles " << interior + 1 << ' ' << cap << ' ' << count << '\n';
        for (const auto& [order, row] : census.by_order)
            std::cout << "order " << interior + 1 << ' ' << order << ' ' << row.edges << ' '
                      << row.neighborhoods << ' ' << row.deficit << ' ' << row.remaining << '\n';
        for (const auto& [order, row] : census.lifts)
            std::cout << "lifts " << interior + 1 << ' ' << order << ' ' << row.bases << ' '
                      << row.checked << ' ' << row.allowed << ' ' << row.missing_labels << ' '
                      << row.singleton_excess << ' ' << row.recombined << ' ' << row.pair_deficit << ' '
                      << row.empty_neighbors << ' ' << row.checked_pairs << ' ' << row.allowed_pairs << '\n';
        for (const auto& [order, count] : census.repeated_lifts)
            std::cout << "repeat " << interior + 1 << ' ' << order << ' ' << count << '\n';
        for (const auto& [order, count] : census.extra_checks)
            std::cout << "extra " << interior + 1 << ' ' << order << ' ' << count << '\n';
        for (const auto& [features, count] : census.layer_profiles) {
            std::cout << "layers " << interior + 1;
            for (int feature : features) std::cout << ' ' << feature;
            std::cout << ' ' << count << '\n';
        }
        std::cout << std::flush;
    }
}
