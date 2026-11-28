// Propose the endpoint branches for one six-pair prefix. Lean checks each proposal.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <string>
#include <vector>

constexpr int order = 20, span = 150, degree = 15;
constexpr std::size_t width = 192;
using Mask = std::bitset<width>;

struct State {
    Mask marks, reflection, gaps, allowed;
    unsigned count = 0;

    void add(int position) {
        if (marks[position]) return;
        gaps |= (marks >> position) | (reflection >> (span - position));
        marks.set(position);
        reflection.set(span - position);
        ++count;
    }
};

struct Record {
    std::uint32_t parent, instruction;
    State state;
    Mask payload;
};

struct Search {
    unsigned limit;
    int scalar_trigger;
    bool record;
    unsigned visits = 0;
    std::vector<Record> trace{};

    bool explore(const State& state, std::uint32_t parent = UINT32_MAX) {
        if (++visits > limit) return false;
        const unsigned node = visits - 1;
        if (record) trace.push_back({parent, 0, state, {}});
        const int remaining = order - static_cast<int>(state.count);
        const int missing = span + 1 - static_cast<int>(state.gaps.count());
        if (remaining < 0 || missing > remaining * degree) return true;
        if (missing == 0) return false;

        std::array<Mask, width> cross;
        Mask candidates = state.allowed;
        for (int p = 0; p <= span; ++p) {
            if (!candidates[p] || state.marks[p]) continue;
            cross[p] = ((state.marks >> p) | (state.reflection >> (span-p))) & ~state.gaps;
            if (missing > degree * (remaining-1) + static_cast<int>(cross[p].count()))
                candidates.reset(p);
        }

        // Try the highest distance first to settle ties. A pair with one old
        // endpoint receives weight five, and a pair with two new endpoints one.
        int best_score = 99999, distance = -1;
        Mask best_starts;
        for (int d = span; d > 0; --d) {
            if (state.gaps[d]) continue;
            const Mask starts = candidates & (candidates >> d);
            Mask feasible;
            int score = 0;
            for (auto p = starts._Find_first(); p < width; p = starts._Find_next(p)) {
                const auto q = p + d;
                const bool both_new = !state.marks[p] && !state.marks[q];
                if (both_new && missing > degree * (remaining-2)) {
                    const Mask gain = cross[p] | cross[q];
                    const int added = static_cast<int>(gain.count()) + !gain[d];
                    if (missing > degree * (remaining-2) + added) continue;
                }
                feasible.set(p);
                score += both_new ? 1 : 5;
                if (score >= best_score) break;
            }
            if (score < best_score) {
                best_score = score;
                distance = d;
                best_starts = feasible;
            }
            if (best_score == 0) break;
        }
        if (distance < 1) return false;

        if (scalar_trigger > 0 && static_cast<int>(best_starts.count()) >= scalar_trigger && remaining > 0) {
            std::array<int,width> scores{};
            int count = 0;
            for (auto p = state.allowed._Find_first(); p < width; p = state.allowed._Find_next(p)) {
                if (!state.marks[p]) scores[count++] = static_cast<int>(cross[p].count());
            }
            std::sort(scores.begin(), scores.begin()+count, std::greater<int>());
            int sum = 0;
            for (int i = 0; i < std::min(remaining,count); ++i) sum += scores[i];
            const int budget = std::min(remaining*(remaining-1)/2, degree*remaining-missing);
            if (budget + sum < missing) {
                if (record) {
                    trace[node].instruction = span + 2;
                    trace[node].payload = Mask(count < remaining ? 0 : scores[remaining-1]);
                }
                return true;
            }
        }

        if (record) trace[node].instruction = distance;
        State siblings = state;
        const Mask starts = state.allowed & (state.allowed >> distance);
        for (int p = span-distance; p >= 0; --p) {
            if (!starts[p]) continue;
            const int q = p + distance;
            if (siblings.allowed[p] && siblings.allowed[q] && best_starts[p]) {
                State child = siblings;
                child.add(p);
                child.add(q);
                if (record) trace[node].payload.set(p);
                if (!explore(child,node)) return false;
            }
            if (state.marks[p]) siblings.allowed.reset(q);
            if (state.marks[q]) siblings.allowed.reset(p);
        }
        return true;
    }
};

void write_record(std::ostream& out, const Record& record) {
    std::array<unsigned char,132> data{};
    std::size_t cursor = 0;
    auto append = [&](std::uint64_t value, int bytes) {
        for (int i = 0; i < bytes; ++i) {
            data[cursor++] = static_cast<unsigned char>(value & 255);
            value >>= 8;
        }
    };
    append(record.parent,4);
    append(record.instruction,4);
    append(record.state.count,4);
    for (Mask value : {record.state.marks, record.state.reflection, record.state.gaps,
                       record.state.allowed, record.payload}) {
        for (int i = 0; i < 3; ++i) {
            append((value & Mask(UINT64_MAX)).to_ullong(),8);
            value >>= 64;
        }
    }
    out.write(reinterpret_cast<const char*>(data.data()),data.size());
}

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    const std::string prefix = argv[1], output = argv[4];
    if (prefix.size() != 6 || prefix.find_first_not_of("0123") != std::string::npos) return 2;
    Search search{static_cast<unsigned>(std::stoul(argv[2])), std::stoi(argv[3]), output != "-"};
    State initial;
    initial.gaps.set(0);
    for (int p = 0; p <= span; ++p) initial.allowed.set(p);
    initial.add(0);
    initial.add(span);
    for (int p = 1; p <= 6; ++p) {
        const int digit = prefix[p-1] - '0';
        if (digit & 1) initial.add(p); else initial.allowed.reset(p);
        if (digit & 2) initial.add(span-p); else initial.allowed.reset(span-p);
    }
    if (!search.explore(initial)) return 1;
    if (search.record) {
        std::ofstream file(output,std::ios::binary);
        for (const auto& row : search.trace) write_record(file,row);
        if (!file) return 3;
    }
    std::cout << search.visits << '\n';
}
