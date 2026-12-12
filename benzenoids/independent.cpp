// Independent check via fixed polyhexes, a flood fill, union-find and Floyd-Warshall.
// The anchor at (15,15) is first in row-major order. At most ten steps
// separate any two cells, so the 32 x 32 frame includes a free outer layer.
// Print the same columns as census.cpp. Fixed-shape totals go to stderr.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
const int B = 32, O = 15 * B + 15, D[] = {1, 32, 31, -1, -32, -31};
bool in[B * B], blocked[B * B];
int points[12];
using shape = array<int, 11>;
long long fixedn[12] = {}, freeq[12] = {}, simple[12] = {}, cat[12] = {};
using Sig = vector<short>;
map<Sig, int> key[12][3];
set<array<int, 3>> groups[12], catgroups[12];
set<int> catkey[12][3];
int N;
bool rep(int h) {
    // Decode to cube coordinates. Quotient by every permutation and global inversion.
    int axes[3][11];
    for (int j = 0; j < h; ++j) {
        int u = points[j] % B - 15, v = points[j] / B - 15;
        axes[0][j] = u;
        axes[1][j] = v;
        axes[2][j] = -u - v;
    }
    shape s{};
    for (int i = 0; i < h; ++i)
        s[i] = points[i] - O;
    sort(s.begin(), s.begin() + h);
    for (int a = 0; a < 3; ++a)
        for (int b = 0; b < 3; ++b)
            if (a != b)
                for (int e : {1, -1}) {
                    shape f{};
                    for (int k = 0; k < h; ++k)
                        f[k] = e * (axes[a][k] + B * axes[b][k]);
                    sort(f.begin(), f.begin() + h);
                    for (int k = 1; k < h; ++k) {
                        if (f[k] - f[0] < s[k])
                            return false;
                        if (f[k] - f[0] > s[k])
                            break;
                    }
                }
    return true;
}
bool holefree(int h) {
    int xlo = 15, xhi = 15, ylo = 15, yhi = 15;
    for (int k = 0; k < h; k++) {
        int p = points[k];
        xlo = min(xlo, p % B);
        xhi = max(xhi, p % B);
        yhi = max(yhi, p / B);
    }
    xlo--;
    xhi++;
    ylo--;
    yhi++;
    int q[1024];
    q[0] = xlo + B * ylo;
    int last = 1;
    bool seen[1024] = {};
    seen[q[0]] = 1;
    for (int j = 0; j < last; ++j)
        for (int d : D) {
            int v = q[j] + d;
            if (v % B < xlo || v % B > xhi || v / B < ylo || v / B > yhi || in[v] || seen[v])
                continue;
            q[last++] = v;
            seen[v] = 1;
        }
    return last + h == (xhi - xlo + 1) * (yhi - ylo + 1);
}
int par[66];
int rt(int u) { return par[u] == u ? u : par[u] = rt(par[u]); }
void unify(int i, int j) { par[rt(i)] = rt(j); }
void process(int h) {
    ++fixedn[h];
    if (!rep(h))
        return;
    ++freeq[h];
    if (!holefree(h))
        return;
    ++simple[h];
    // build disjoint hexagons then identify the vertices on shared edges
    for (int j = 0; j < h * 6; ++j)
        par[j] = j;
    int share = 0;
    for (int j = 0; j < h; ++j)
        for (int i = 0; i < j; ++i)
            for (int d = 0; d < 6; ++d) {
                if (points[j] + D[d] == points[i]) {
                    ++share;
                    unify(6 * j + d, 6 * i + (d + 4) % 6);
                    unify(6 * j + (d + 1) % 6, 6 * i + (d + 3) % 6);
                }
            }
    bool isc = share == h - 1;
    cat[h] += isc;
    int nv = 0, re[66] = {};
    for (int j = 0; j < h * 6; ++j)
        if (rt(j) == j)
            re[j] = nv++;
    short d[48][48];
    for (int i = 0; i < nv; ++i)
        for (int j = 0; j < nv; ++j)
            d[i][j] = (i == j ? 0 : 100);
    vector<pair<int, int>> bonds;
    for (int j = 0; j < h * 6; ++j) {
        int a = re[rt(j)], b = re[rt(j % 6 == 5 ? j - 5 : j + 1)];
        if (d[a][b] != 1)
            bonds.emplace_back(a, b);
        d[a][b] = d[b][a] = 1;
    }
    for (int k = 0; k < nv; ++k)
        for (int i = 0; i < nv; ++i) {
            auto dik = d[i][k];
            if (dik >= 100)
                continue;
            for (int j = 0; j < nv; ++j)
                d[i][j] = min<int>(d[i][j], dik + d[k][j]);
        }
    Sig th, sg(530), pi(57);
    short e[48][56];
    for (int i = 0; i < nv; ++i) {
        th.push_back(accumulate(d[i], d[i] + nv, 0));
        int q = 0;
        for (auto [x, y] : bonds)
            e[i][q++] = min(d[i][x], d[i][y]);
    }
    sort(th.begin(), th.end());
    for (int i = 0; i < nv; ++i)
        for (int j = 0; j < i; ++j) {
            int a = 0, b = 0, tie = 0;
            for (int k = 0; k < nv; ++k) {
                a += d[i][k] < d[j][k];
                b += d[i][k] == d[j][k];
            }
            for (size_t k = 0; k < bonds.size(); ++k)
                tie += e[i][k] == e[j][k];
            ++sg[a * (nv - a - b)];
            ++pi[bonds.size() - tie];
        }
#ifdef BENZENOID_LEAN_RECORDS
    // Optional arithmetic check. Export only the layers below each proposed
    // threshold. The sorted transmissions and the sum of all P13 exponents
    // are sufficient to separate the records in these layers.
    if (h <= 8 || (h <= 10 && isc)) {
        int moment = 0;
        for (size_t j = 0; j < sg.size(); ++j)
            moment += int(j) * sg[j];
        cout << "record " << h << ' ' << moment;
        for (int u : th)
            cout << ' ' << u;
        cout << '\n';
    }
#endif
    auto tag = [&](Sig &v, int j) {
        auto &m = key[h][j];
        int x = m.emplace(v, m.size()).first->second;
        if (isc)
            catkey[h][j].insert(x);
        return x;
    };
    array<int, 3> code = {tag(th, 0), tag(pi, 1), tag(sg, 2)};
    groups[h].insert(code);
    if (isc)
        catgroups[h].insert(code);
}
void grow(int h, vector<int> frontier) {
    // Redelmeier: exclude every sibling already processed until this level finishes.
    vector<int> undo;
    while (!frontier.empty()) {
        int p = frontier.back();
        frontier.pop_back();
        in[p] = 1;
        points[h] = p;
        if (h + 1 == N)
            process(N);
        else {
            vector<int> next(frontier);
            for (int d : D) {
                int w = p + d;
                if (w <= O || blocked[w] || in[w] ||
                    find(next.begin(), next.end(), w) != next.end())
                    continue;
                next.push_back(w);
            }
            grow(h + 1, next);
        }
        in[p] = 0;
        blocked[p] = 1;
        undo.push_back(p);
    }
    for (int x : undo)
        blocked[x] = 0;
}
int main() {
    cout << "h free simple cata P04 P06 P13 joint cat04 cat06 cat13 catJoint" << endl;
    for (N = 1; N <= 11; ++N) {
        grow(0, {O});
        int h = N;
        cerr << "h=" << h << " fixed=" << fixedn[h] << endl;
        cout << h << ' ' << freeq[h] << ' ' << simple[h] << ' ' << cat[h];
        for (auto &m : key[h])
            cout << ' ' << m.size();
        cout << ' ' << groups[h].size();
        for (auto &m : catkey[h])
            cout << ' ' << m.size();
        cout << ' ' << catgroups[h].size() << endl;
        for (auto &m : key[h])
            m.clear();
    }
}
