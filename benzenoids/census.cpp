// c++ -std=c++17 -O3 census.cpp -o /tmp/census && /tmp/census
// Counts are exact: every key is an entire polynomial or tuple, never a digest.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using namespace std;
using Point = pair<int, int>;
using Shape = vector<Point>;
using Coeff = vector<unsigned short>; // <= C(46,2) = 1035 pairs
const Shape directions = {{1, 0}, {0, 1}, {-1, 1}, {-1, 0}, {0, -1}, {1, -1}};

Shape canonical(Shape s) {
    Shape best;
    for (int i = 0; i < 6; ++i) {
        for (bool mirror : {false, true}) {
            Shape a = s;
            if (mirror)
                for (auto &[x, y] : a)
                    swap(x, y);
            sort(a.begin(), a.end());
            auto [u, v] = a.front();
            for (auto &[x, y] : a) {
                x -= u;
                y -= v;
            }
            if (best.empty() || a < best)
                best = a;
        }
        for (auto &p : s)
            p = {-p.second, p.first + p.second};
    }
    return best;
}

set<Shape> extend(const set<Shape> &layer) {
    set<Shape> next;
    for (const auto &s : layer) {
        set<Point> boundary;
        for (auto [x, y] : s)
            for (auto [i, j] : directions)
                boundary.emplace(x + i, y + j);
        for (auto p : s)
            boundary.erase(p);
        for (auto p : boundary) {
            Shape t = s;
            t.push_back(p);
            next.insert(canonical(t));
        }
    }
    return next; // Keep even the shapes with holes as intermediate parents.
}

struct Graph {
    int n;
    set<pair<int, int>> edges;
    explicit Graph(const Shape &s) {
        // Integer coordinates after independent scaling of the two axes.
        const Shape corners = {{1, 1}, {0, 2}, {-1, 1}, {-1, -1}, {0, -2}, {1, -1}};
        map<Point, int> ids;
        for (auto [x, y] : s) {
            vector<int> ring;
            for (auto [u, v] : corners) {
                Point p = {2 * x + y + u, 3 * y + v};
                ring.push_back(ids.emplace(p, int(ids.size())).first->second);
            }
            for (int i = 0; i < 6; ++i)
                edges.insert(minmax(ring[i], ring[(i + 1) % 6]));
        }
        n = int(ids.size());
    }
    // All three histograms have fixed lengths. Maximum transmission < 46^2,
    // maximum number of edges <= 56, maximum product <= 23^2.
    array<Coeff, 3> signature() const {
        if (n > 46 || edges.size() > 56)
            throw logic_error("bounds exceeded");
        vector<vector<int>> adj(n);
        for (auto [u, v] : edges) {
            adj[u].push_back(v);
            adj[v].push_back(u);
        }
        int d[46][46], de[46][56];
        Coeff th(46 * 46), pi(57), sg(530);
        for (int u = 0; u < n; ++u) {
            int q[46] = {u}, end = 1;
            fill_n(d[u], n, -1);
            d[u][u] = 0;
            for (int j = 0; j < end; ++j) {
                int a = q[j];
                for (int b : adj[a])
                    if (d[u][b] < 0) {
                        d[u][b] = d[u][a] + 1;
                        q[end++] = b;
                    }
            }
            if (end != n)
                throw logic_error("disconnected");
            ++th[accumulate(d[u], d[u] + n, 0)];
            int k = 0;
            for (auto [a, b] : edges)
                de[u][k++] = min(d[u][a], d[u][b]);
        }
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < u; ++v) {
                int a = 0, b = 0, c = 0;
                for (int w = 0; w < n; ++w) {
                    a += d[u][w] < d[v][w];
                    b += d[u][w] > d[v][w];
                }
                for (size_t j = 0; j < edges.size(); ++j)
                    c += de[u][j] != de[v][j];
                ++pi[c];
                ++sg[a * b];
            }
        // Sparse P04 as sorted exponents. Retain all multiplicities.
        Coeff exponents;
        for (size_t j = 0; j < th.size(); ++j)
            exponents.insert(exponents.end(), th[j], j);
        return {exponents, pi, sg};
    }
};

int main() {
    set<Shape> layer = {{{0, 0}}};
    cout << "h free simple cata P04 P06 P13 joint cat04 cat06 cat13 catJoint" << endl;
    for (int h = 1; h <= 11; ++h) {
        if (h > 1)
            layer = extend(layer);
        array<map<Coeff, int>, 3> keys;
        set<array<int, 3>> triples, catTriples;
        array<set<int>, 3> catKeys;
        map<int, Shape> first;
        int simple = 0, cata = 0;
        for (const Shape &s : layer) {
            Graph g(s);
            if (int(g.edges.size()) - g.n + 1 != h)
                continue; // Euler, bounded faces
            ++simple;

            auto p = g.signature();
            array<int, 3> id;
            for (int j = 0; j < 3; ++j)
                id[j] = keys[j].emplace(p[j], int(keys[j].size())).first->second;
            triples.insert(id);
            if (g.n == 4 * h + 2) {
                ++cata;
                catTriples.insert(id);
                for (int j = 0; j < 3; ++j)
                    catKeys[j].insert(id[j]);
            }
            // Emit every repeat of P13 with its representative. The companion
            // Python checker recomputes P13 and separates the class with P05.
            auto [it, unique] = first.emplace(id[2], s);
            if (!unique) {
                cerr << h << ' ' << id[2];
                for (const Shape &t : {it->second, s}) {
                    cerr << ' ';
                    for (auto [x, y] : t)
                        cerr << '(' << x << ',' << y << ')';
                }
                cerr << '\n';
            }
        }
        cout << h << ' ' << layer.size() << ' ' << simple << ' ' << cata;
        for (const auto &m : keys)
            cout << ' ' << m.size();
        cout << ' ' << triples.size();
        for (const auto &m : catKeys)
            cout << ' ' << m.size();
        cout << ' ' << catTriples.size() << endl;
    }
}
