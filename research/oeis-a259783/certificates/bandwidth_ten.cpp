#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

// A 1 in the 20-bit window marks an occupied column before revealing the next row.
// Incoming arcs are enumerated at the target, which avoids concurrent additions.
int main(int argc, char** argv) {
    if (argc != 3) return 1;
    constexpr int width = 10, span = 2 * width, full = (1 << span) - 1;
    constexpr uint32_t prime = 65521;
    const int terms = std::stoi(argv[1]);
    std::ofstream out(argv[2]);
    if (terms < 1 || !out) return 1;
    std::vector<int> index(1 << span, -1), masks;
    for (int mask = 0; mask <= full; ++mask) {
        if (__builtin_popcount(static_cast<unsigned>(mask)) == width) {
            index[mask] = masks.size();
            masks.push_back(mask);
        }
    }
    const int states = masks.size(), half = states / 2;
    const int boundary = index[(1 << width) - 1];
    std::vector<std::array<uint32_t, width+1>> sum_from(half);
    std::vector<int> copy_from(half);
    for (int j=0; j<states; ++j) {
        const int dst = masks[j];
        if (dst & (1 << (span-1))) {
            copy_from[j-half] = index[((dst << 1) & full) | 1];
        } else {
            auto& previous = sum_from[j];
            previous.fill(states); // Extra zero component for the forbidden diagonal.
            int count=0;
            previous[count++] = index[dst << 1];
            for (int off=1; off<span; ++off) {
                if (off != width && ((dst << 1) & (1 << off))) {
                    previous[count++] = index[((dst << 1) ^ (1 << off)) | 1];
                }
            }
        }
    }
    std::vector<uint32_t> a(states+1), b(states+1);
    a[boundary]=1;
    const auto start=std::chrono::steady_clock::now();
    for (int n=0; n<terms; ++n) {
        out << a[boundary] << '\n';
        if (n%10000==0) {
            out.flush();
            std::cerr << n << " / " << terms << ", " << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count() << " s\n";
        }
        for (int j=0; j<half; ++j) {
            unsigned value=0;
            for (int pred : sum_from[j]) value += a[pred];
            b[j] = value % prime;
            b[half+j] = a[copy_from[j]];
        }
        a.swap(b);
    }
    return out ? 0 : 1;
}
