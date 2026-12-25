#include <cstdint>
#include <cstdio>
// Integer-only exhaustive certificate for p=61, k=15, G<=16.
// Build with GCC or Clang, e.g. g++ -O3 -march=native -std=c++17.
// A bit denotes one residue. All shifts are by 0..61 on unsigned words.
// The group of translations and square dilations preserves both tests.
using U = uint64_t;
constexpr int P = 61, L = 11;
constexpr U bit(int i) { return U(1) << i; }
constexpr U M = bit(P) - 1;
int pop(U x) { return __builtin_popcountll(x); }
int take(U &x) {
  int i = __builtin_ctzll(x);
  x &= x - 1;
  return i;
}
U qr, pairb[P], tri[P][P], quad[P][P][P];
bool unexpected = false;
long long nodes = 0, hits = 0;
// Insert elements in increasing order. rev reverses bits 0..60.
// sj: at least j unordered distinct-element sums. diag: doubled elements.
// dj: at least j differences after a unit head start on nonsquares.
struct State {
  U a = 0, rev = 0, s1 = 0, s2 = 0, s3 = 0, d1 = M ^ qr, d2 = 0, d3 = 0, d4 = 0,
    d5 = 0, diag = 0;
  int cost = 0;
  bool add(int x) {
    U s = ((a << x) & M) | (a >> (P - x));
    if (s & s3)
      return false;
    s3 |= s & s2;
    s2 |= s & s1;
    s1 |= s;
    diag |= bit((x + x) % P);
    // l and h mark old-x and x-old. Each direction is injective.
    U l = (a << (P - x)) & M, h = rev >> (P - 1 - x);
    U one = l | h, two = l & h;
    // For excesses 1,2,3,... charge increments 1,2,2,... .
    // The total is at most sum u_+(u_++1)/2 <= G/2 at any completion.
    cost += pop(one & d4) + pop(two & d3) + pop(one & d5) + pop(two & d4);
    if (cost > 8)
      return false;
    d5 |= (d4 & one) | (d3 & two);
    d4 |= (d3 & one) | (d2 & two);
    d3 |= (d2 & one) | (d1 & two);
    d2 |= (d1 & one) | two;
    d1 |= one;
    a |= bit(x);
    rev |= bit(P - 1 - x);
    return true;
  }
};
// Forbidden suffixes are stored by their first 1, 2 or 3 elements.
// Omitting some tests near the leaves merely retains extra candidates.
void search(const State &s, U left, int need, U suffix) {
  while (pop(left) >= need) {
    int x = take(left);
    nodes++;
    State z = s;
    if (!z.add(x))
      continue;
    if (need == 1) {
      if ((z.diag | z.s1) != M)
        continue;
      int g = 0;
      for (int j = 1; j < P; j++) {
        int u =
            pop(z.a & ((z.a >> j) | (z.a << (P - j)))) - 3 - int((qr >> j) & 1);
        g += u * u;
      }
      if (g <= 16) {
        printf("HIT %llx %d\n", (unsigned long long)z.a, g);
        if (z.a != 0x30484440041202fULL || g != 16)
          unexpected = true;
        hits++;
      }
      continue;
    }
    U ok = left & ~pairb[x];
    if (need >= 4) {
      U t = suffix;
      while (t) {
        int i = take(t);
        ok &= ~tri[i][x];
        if (need >= 6) {
          U v = t;
          while (v)
            ok &= ~quad[i][take(v)][x];
        }
      }
    }
    search(z, ok, need - 1, suffix | bit(x));
  }
}
int main() {
  for (int i = 1; i < P; i++)
    qr |= bit(i * i % P);
  // A solution has delta(1)>0, so its lexicographically greatest
  // affine image starts with 11. The high bit of w represents residue 0.
  for (int w = (1 << L) - 1; w >= 3 * (1 << (L - 2)); w--) {
    State z;
    bool good = true;
    for (int i = 0; i < L; i++)
      if (w & bit(L - 1 - i))
        if (!z.add(i)) {
          good = false;
          break;
        }
    if (!good)
      continue;
    U left = M ^ (bit(L) - 1);
    for (int i = L; i < P; i++)
      for (int j = i; j < P; j++) {
        pairb[j] = 0;
        tri[i][j] = 0;
        for (int k = j; k < P; k++)
          quad[i][j][k] = 0;
      }
    // If an image contains all earlier ones and fills a zero, it is
    // lexicographically greater (possibly already at an earlier zero).
    // Test only forbidden patterns requiring at most four new elements.
    for (int a = 0; a < P && good; a++)
      for (int b = 1; b < P && good; b++)
        if (qr & bit(b)) {
          U req = 0;
          for (int i = 0; i < L; i++) {
            U f = bit((a + b * i) % P);
            if (z.a & bit(i))
              req |= f;
            else {
              U u = (req | f) & ~z.a;
              if (u & (bit(L) - 1))
                continue;
              if (!u) {
                good = false;
                break;
              }
              int x = take(u);
              if (!u) {
                left &= ~bit(x);
                continue;
              }
              int y = take(u);
              if (!u) {
                pairb[x] |= bit(y);
                continue;
              }
              int j = take(u);
              if (!u) {
                tri[x][y] |= bit(j);
                continue;
              }
              if (pop(u) == 1)
                quad[x][y][j] |= u;
            }
          }
        }
    if (good)
      search(z, left, 15 - pop(z.a), 0);
  }
  printf("END %lld %lld\n", nodes, hits);
  return unexpected || hits != 1 || nodes != 3894241768LL;
}
