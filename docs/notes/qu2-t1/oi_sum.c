/* Compiled Crane-Yetter closed state sum: reads tables and the factor structure of one ordered complex
   from stdin, sums over colourings with pruning, prints Re Im of Z and the node count. Mirrors ordering_independence.py
   (cy_moves_check weights: delta, tetw, vat = cyVertexLoc with conjugation). */
#include <stdio.h>
#include <stdlib.h>
#include <complex.h>
#include <math.h>
static int R, LX, NF, NFAC; static int *order_, *range_, *nready, **ready; static int *ftype, (*fdat)[16];
static double *DEL, *TH, *TET; static double complex *RBR; static int col[256]; static long long nodes = 0;
#define TH3(a,b,c) TH[((a)*LX+(b))*LX+(c)]
#define TET6(A,B,E,C,D,F) TET[(((((A)*LX+(B))*LX+(E))*LX+(C))*LX+(D))*LX+(F)]
static int pr(int x) { return x * (x + 2); }
static long long fdiv(long long a, long long b) { long long q = a / b; if ((a % b != 0) && ((a < 0) != (b < 0))) q--; return q; }
static long long pmod(long long a, long long b) { long long m = a % b; return m < 0 ? m + b : m; }
static int tri(int x, int y, int z) { return (x + y + z) % 2 == 0 && z <= x + y && x <= y + z && y <= x + z; }
static int qadm(int a, int b, int c) { return tri(a, b, c) && a + b + c <= 2 * (R - 2); }
static double complex vloc(const int *J, const int *T) {
  /* combinations(range(5),3) order: 012 013 014 023 024 034 123 124 134 234 */
  int j012 = J[0], j013 = J[1], j014 = J[2], j023 = J[3], j024 = J[4], j034 = J[5], j123 = J[6], j124 = J[7],
      j134 = J[8], j234 = J[9];
  int a[6] = {j234, T[0], j123, T[4], j012, T[3]}, b[6] = {T[3], j014, T[2], j034, T[1], j234};
  int c[5] = {j124, j134, j013, j023, j024};
  long long P = fdiv(-pr(T[4]) + pr(T[3]) - pr(T[2]) - pr(T[0]) + pr(j013) + pr(j123) + pr(j134) + pr(j234), 2);
  long long s = fdiv((j123 + j134 - T[0]) + (j034 + j023 - T[1]) + (j234 + j024 - T[1]) + (j013 + j034 - T[2])
                     + (j024 + j012 - T[3]) + (j012 + j023 - T[4]), 2);
  double complex tot = 0;
  for (int x = 0; x <= 2 * (R - 2); x++) {
    if (!qadm(a[0], b[0], x)) continue;
    double pt = 1.0;
    for (int t = 0; t < 5; t++) {
      double th = TH3(a[t + 1], b[t + 1], x);
      double te = TET6(a[t], a[t + 1], x, b[t + 1], b[t], c[t]);
      pt *= (th == 0.0) ? 0.0 : te / th;
    }
    tot += DEL[x] * RBR[(a[0] * LX + b[0]) * LX + x] * pt;
  }
  double complex qP = cexp(_Complex_I * M_PI * (double)P / (2.0 * R));
  double sg = pmod(s, 2) ? -1.0 : 1.0;
  return sg * qP * tot;
}
static double complex factor(int f) {
  int *d = fdat[f];
  if (ftype[f] == 0) return DEL[col[d[0]]];
  if (ftype[f] == 1) {
    int i = col[d[0]];
    double den = TH3(i, col[d[1]], col[d[3]]) * TH3(i, col[d[2]], col[d[4]]);
    return den == 0.0 ? 0.0 : DEL[i] / den;
  }
  int J[10], Iv[5];
  for (int k = 0; k < 10; k++) J[k] = col[d[k]];
  for (int k = 0; k < 5; k++) Iv[k] = col[d[10 + k]];
  double complex v = vloc(J, Iv);
  return d[15] == 1 ? v : conj(v);
}
static double complex go(int k, double complex acc) {
  nodes++;
  if (k == NF) return acc;
  double complex tot = 0; int f = order_[k];
  for (int v = 0; v < range_[k]; v++) {
    col[f] = v; double complex a = acc;
    for (int t = 0; t < nready[k]; t++) { a *= factor(ready[k][t]); if (a == 0) break; }
    if (a == 0) continue;
    tot += go(k + 1, a);
  }
  return tot;
}
int main(void) {
  if (scanf("%d %d", &R, &LX) != 2) return 1;
  DEL = malloc(sizeof(double) * LX); TH = malloc(sizeof(double) * LX * LX * LX);
  TET = malloc(sizeof(double) * LX * LX * LX * LX * LX * LX); RBR = malloc(sizeof(double complex) * LX * LX * LX);
  for (int i = 0; i < LX; i++) scanf("%lf", &DEL[i]);
  for (int i = 0; i < LX * LX * LX; i++) scanf("%lf", &TH[i]);
  for (int i = 0; i < LX * LX * LX * LX * LX * LX; i++) scanf("%lf", &TET[i]);
  for (int i = 0; i < LX * LX * LX; i++) { double re, im; scanf("%lf %lf", &re, &im); RBR[i] = re + _Complex_I * im; }
  scanf("%d %d", &NF, &NFAC);
  order_ = malloc(sizeof(int) * NF); range_ = malloc(sizeof(int) * NF); nready = calloc(NF, sizeof(int));
  ready = malloc(sizeof(int *) * NF); ftype = malloc(sizeof(int) * NFAC); fdat = malloc(sizeof(int[16]) * NFAC);
  for (int k = 0; k < NF; k++) scanf("%d %d", &order_[k], &range_[k]);
  for (int k = 0; k < NF; k++) ready[k] = malloc(sizeof(int) * NFAC);
  for (int f = 0; f < NFAC; f++) {
    int lvl; scanf("%d %d", &ftype[f], &lvl);
    for (int t = 0; t < 16; t++) scanf("%d", &fdat[f][t]);
    ready[lvl][nready[lvl]++] = f;
  }
  double complex z = go(0, 1.0);
  printf("%.15e %.15e %lld\n", creal(z), cimag(z), nodes);
  return 0;
}
