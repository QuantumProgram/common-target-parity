// Exact meet-in-the-middle search on five labelled wires. Build with C++17.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Frame = std::array<unsigned, 5>;
using Key = std::uint32_t;
using Mask = unsigned;
constexpr Frame identity{1, 2, 4, 8, 16};
constexpr int half_length = 6;
constexpr Mask full = 127;  // seven required parities besides the initial last wire

int popcount(Mask x) {
    int count = 0;
    while (x) {
        x &= x - 1;
        ++count;
    }
    return count;
}

std::array<Mask, 32> mark_bits() {
    std::array<Mask, 32> labels{};
    unsigned next = 0;
    for (unsigned controls = 1; controls < 16; ++controls) {
        if (popcount(controls) % 2 == 0) {
            labels[16 + controls] = 1u << next++;
        }
    }
    return labels;
}

Key encode(const Frame& frame) {
    Key key = 0;
    for (unsigned row : frame) key = (key << 5) | row;
    return key;
}

Frame decode(Key key) {
    Frame frame{};
    for (auto it = frame.rbegin(); it != frame.rend(); ++it) {
        *it = key & 31;
        key >>= 5;
    }
    return frame;
}

struct Search {
    const std::array<Mask, 32> label = mark_bits();
    std::unordered_map<Key, std::vector<Mask>> histories;
    int maximum = 0;

    // Every gate is its own inverse. Consecutive identical gates are legal.
    void enumerate(Frame& frame, int remaining, Mask seen, bool collect) {
        const int count = popcount(seen);
        // One gate changes only one row, hence adds at most one new mark.
        const int needed = collect ? 7 - maximum : maximum + 1;
        if (count + remaining < needed) return;
        if (!remaining) {
            if (collect) {
                auto& bucket = histories[encode(frame)];
                if (std::find(bucket.begin(), bucket.end(), seen) == bucket.end())
                    bucket.push_back(seen);
            } else {
                maximum = std::max(maximum, count);
            }
            return;
        }
        for (unsigned control = 0; control < 5; ++control) {
            for (unsigned target = 0; target < 5; ++target) {
                if (control == target) continue;
                frame[target] ^= frame[control];
                enumerate(frame, remaining - 1, seen | label[frame[target]], collect);
                frame[target] ^= frame[control];
            }
        }
    }

    bool compatible(const std::vector<Mask>& left, Key right) const {
        auto it = histories.find(right);
        if (it == histories.end()) return false;
        for (Mask a : left)
            for (Mask b : it->second)
                if ((a | b) == full) return true;
        return false;
    }

    bool has_loop(bool middle_gate) const {
        for (const auto& [key, left] : histories) {
            if (!middle_gate) {
                if (compatible(left, key)) return true;
                continue;
            }
            Frame frame = decode(key);
            for (unsigned control = 0; control < 5; ++control) {
                for (unsigned target = 0; target < 5; ++target) {
                    if (control == target) continue;
                    frame[target] ^= frame[control];
                    bool found = compatible(left, encode(frame));
                    frame[target] ^= frame[control];
                    if (found) return true;
                }
            }
        }
        return false;
    }
};

int main() {
    Search search;
    Frame frame = identity;
    search.enumerate(frame, half_length, 0, false);
    search.enumerate(frame, half_length, 0, true);
    if (frame != identity) throw std::logic_error("unbalanced search");
    std::size_t profiles = 0;
    for (const auto& bucket : search.histories) profiles += bucket.second.size();
    const bool match12 = search.has_loop(false);
    const bool match13 = search.has_loop(true);
    std::cout << "Maximum new marks in six gates = " << search.maximum
              << "\nRetained frames = " << search.histories.size()
              << "\nRetained (frame, mask) pairs = " << profiles
              << "\nClosed covering walk of length 12 = " << std::boolalpha << match12
              << "\nClosed covering walk of length 13 = " << match13 << '\n';
    if (search.maximum != 4 || search.histories.size() != 92679 || profiles != 130806
        || match12 || match13) {
        throw std::logic_error("The search disagrees with the five-wire certificate");
    }
}
